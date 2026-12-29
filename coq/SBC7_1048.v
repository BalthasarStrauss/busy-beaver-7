(* SBC7_1048.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1048) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_1048_00 : ~halts (TM_from_str "1RB---_1RC1RB_1RD---_1LE0RG_1RD0LF_1LD0LE_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1LD---_1RE0LG_1LD0RF_1RD0RE_1RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_1048_01 : ~halts (TM_from_str "1RB---_1RC1RB_1RD0RA_1RE0LF_0LD1RF_1RA0LG_1LD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_1048_02 : ~halts (TM_from_str "1RB---_1RC1RB_1RD0RB_1LE1RA_1LF0LF_0LG0LE_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1LD0LB_1RE1LA_1RF0RF_0RG0RE_1RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1048_03 : ~halts (TM_from_str "1RB---_1RC1RB_1RD0RE_1LE0LF_0RB0LE_1LC1LG_1LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1048_04 : ~halts (TM_from_str "1RB---_1RC1RB_1RD0RG_1RE0LF_0LD1LG_0LC1LD_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1048_05 : ~halts (TM_from_str "1RB---_1RC1RB_1RD0RG_1RE0LF_0LD1LG_1LC1LD_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_1048_06 : ~halts (TM_from_str "1RB---_1RC1RB_1RD1LA_1LE0RG_1RD0LF_1LD0LE_1LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1LD1RA_1RE0LG_1LD0RF_1RD0RE_1RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1048_07 : ~halts (TM_from_str "1RB---_1RC1RB_1RD1RE_1LE0RG_1RC0LF_1LA1LD_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1048_08 : ~halts (TM_from_str "1RB---_1RC1RB_1RD1RE_1LE0RG_1RC0LF_1LA1LD_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_1048_09 : ~halts (TM_from_str "1RB---_1RC1RB_1RD1RF_1LE1RA_1LF0LF_0LG0LE_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1LD1LF_1RE1LA_1RF0RF_0RG0RE_1RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1048_10 : ~halts (TM_from_str "1RB---_1RC1RC_0LC0RD_0RE---_1RF0LF_0LG0RA_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1048_11 : ~halts (TM_from_str "1RB---_1RC1RC_0LC0RD_0RE0LF_1RF1RG_0LG0RA_1LE1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_1048_12 : ~halts (TM_from_str "1RB---_1RC1RC_0LC1RD_0RE0LF_1RF1RG_0LG0RA_1LE1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1048_13 : ~halts (TM_from_str "1RB---_1RC1RC_0LD0RD_0RE0RD_1RF0LF_0LG0RA_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1048_14 : ~halts (TM_from_str "1RB---_1RC1RC_0LD0RD_0RE1LB_1RF0LF_0LG0RA_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
