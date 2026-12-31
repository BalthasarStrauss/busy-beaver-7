(* SBC7_13035.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13035) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13035_00 : ~halts (TM_from_str "1RB---_1LC1RB_1LF0LD_1LE1RF_1RD0LG_0RB0LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RF0RD_1RE1LF_1LD0RG_0LB0RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13035_01 : ~halts (TM_from_str "1RB---_1LC1RB_1RD0LB_0RA1RE_1RF0RF_0RC0LG_0RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13035_02 : ~halts (TM_from_str "1RB---_1LC1RB_1RD0LB_0RA1RE_1RF1RG_0RC0RE_0LF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_13035_03 : ~halts (TM_from_str "1RB---_1LC1RC_0LF0RD_1LE0LD_0LC1RF_1RG0LG_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LC_0RF0LD_1RE0RD_0RC1LF_1LG0RG_0LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F C [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13035_04 : ~halts (TM_from_str "1RB---_1LC1RC_0RG0LD_1LE0RF_1RF1RC_0LB1RA_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C A [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13035_05 : ~halts (TM_from_str "1RB---_1LC1RC_1RE1RD_1LF0RE_1LF0RC_1LG0LD_1LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13035_06 : ~halts (TM_from_str "1RB---_1LC1RD_0LD0RB_0RE1LE_1LF0RG_1RC0LA_0RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13035_07 : ~halts (TM_from_str "1RB---_1LC1RD_0LD0RC_1RE0LG_0LE1RF_0RB1RA_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13035_08 : ~halts (TM_from_str "1RB---_1LC1RD_0LD0RD_0RE1RE_0LF0RG_1RG0LG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13035_09 : ~halts (TM_from_str "1RB---_1LC1RD_0LF1LA_0RE1RE_0LF0RG_1RG0LG_0RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13035_10 : ~halts (TM_from_str "1RB---_1LC1RD_0LG1LA_0RB0LE_0RG0LF_0RE0LG_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_0RG1RA_0LB0RE_0LG0RF_0LE0RG_1LD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13035_11 : ~halts (TM_from_str "1RB---_1LC1RD_0RD0LC_0LE0RA_0LF0RC_1RG0LG_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13035_12 : ~halts (TM_from_str "1RB---_1LC1RD_0RF0LD_0LE1LA_1RC1LG_1LD0RD_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_0LF0RD_0RE1RA_1LC1RG_1RD0LD_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13035_13 : ~halts (TM_from_str "1RB---_1LC1RD_1LD1RC_0LF1RE_0LG0RC_1LA1LE_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_1RD1LC_0RF1LE_0RG0LC_1RA1RE_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13035_14 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_1RE0LE_0RF0LG_0LG0RF_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
