(* SBC7_13095.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13095) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13095_00 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE0LF_0RA0RC_0RG0LE_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13095_01 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0LD_1RE1LC_1LD0RA_1RG0RD_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0RE0RD_1LE1RC_1RD0LA_1LG0LD_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13095_02 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB0LD_1RD0RG_0RC1RA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13095_03 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB0LD_1RD1RG_0RC1RA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13095_04 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB0LD_1RD1RG_0RC1RA_1LE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13095_05 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB0LD_1RD1RG_0RC1RA_1RG1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13095_06 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1RD_0RB0LD_1RD1RB_0RG1RA_0LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13095_07 : ~halts (TM_from_str "1RB---_1LC1RF_1LA1LD_1LE1LG_1RB0LD_0LG1RF_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1RA1RD_1RE1RG_1LB0RD_0RG1LF_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13095_08 : ~halts (TM_from_str "1RB---_1LC1RF_1LE0RD_0RA0RC_0LD0RE_1RE0LG_1LE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_13095_09 : ~halts (TM_from_str "1RB---_1LC1RF_1RB0LD_0LE1RD_1LB0LC_1RE1LG_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1LB0RD_0RE1LD_1RB0RC_1LE1RG_0LA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [1] [0] [1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;0;0;1] (@nil Sym) [0;1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13095_10 : ~halts (TM_from_str "1RB---_1LC1RF_1RB0LD_1LE1LC_0RB1RC_1RG0RA_0LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13095_11 : ~halts (TM_from_str "1RB---_1LC1RF_1RB0LD_1LE1RB_1RE1RC_0RA0RG_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13095_12 : ~halts (TM_from_str "1RB---_1LC1RG_0LD0RC_1RE1LF_0RB0LC_0LE0LA_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0RD0LC_1LE1RF_0LB0RC_0RE0RA_0RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13095_13 : ~halts (TM_from_str "1RB---_1LC1RG_0LD0RC_1RE1LF_0RB0LC_0LE0LA_0RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0RD0LC_1LE1RF_0LB0RC_0RE0RA_0LB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13095_14 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0RD_0RB0LB_1RF0LF_0RB0LD_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
