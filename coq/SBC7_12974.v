(* SBC7_12974.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12974) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12974_00 : ~halts (TM_from_str "1RB---_1LC1RD_1LF0RD_1LE0RD_0RB0LC_1RD0LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_1RF0LD_1RE0LD_0LB0RC_1LD0RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_12974_01 : ~halts (TM_from_str "1RB---_1LC1RD_1RC1LB_0RA1LE_0RF0LF_0LG0RE_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_1LC1RB_0LA1RE_0LF0RF_0RG0LE_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [1] [0;1;1] [1] [0;0;0;1;1;1] [1;0;0;1;1;1] [0;1;1;0;1;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12974_02 : ~halts (TM_from_str "1RB---_1LC1RE_0RA0LD_1RA0LG_1RF0RG_0RD1LB_0LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12974_03 : ~halts (TM_from_str "1RB---_1LC1RE_1LA1RD_0LA0RC_1LF0LD_1RE1LG_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RA1LD_0RA0LC_1RF0RD_1LE1RG_1RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_12974_04 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_0LE1LF_1RD0RA_1RG0LG_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_0RE1RF_1LD0LA_1LG0RG_1RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F C [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12974_05 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LB_0RB0LE_0LF1RA_0LA1LG_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1LD0RB_0LB0RE_0RF1LA_0RA1RG_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12974_06 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LB_0RF1RA_1LC0RF_1RB1RG_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_12974_07 : ~halts (TM_from_str "1RB---_1LC1RE_1RF0LD_1LE1RD_0RF0RG_1RB1RA_0LE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12974_08 : ~halts (TM_from_str "1RB---_1LC1RE_1RG1RD_0LF1LE_0RG0LD_1RC1LE_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12974_09 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE0LF_0RA1RE_0RG0LE_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12974_10 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0RD_1RE0LE_0RB0LA_0RG1RG_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12974_11 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB0LD_1RD1RG_1LE1RA_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12974_12 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1LD_0LB0LC_0RA0RE_0RD1RG_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0RE1RD_0RB0RC_0LA0LE_0LD1LG_1RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12974_13 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1RD_0RB0LD_1RD1LC_0RG1RA_0LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=00 d1=01 d1a=11 *)
Lemma sbc7_12974_14 : ~halts (TM_from_str "1RB---_1LC1RF_1LE1LD_0LC0RG_1LA0RE_1RB0RD_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1RE1RD_0RC0LG_1RA0LE_1LB0LD_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C D [1] [0] [1] [0] [0;0] [0;1] [1;1] [1;1] [1;0] 15000%N. Qed.
