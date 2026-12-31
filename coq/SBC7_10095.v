(* SBC7_10095.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10095) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1011 *)
Lemma sbc7_10095_00 : ~halts (TM_from_str "1RB1LF_1RC0RG_0LD0RA_0RG1RE_1LE0LA_0RF0LC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10095_01 : ~halts (TM_from_str "1RB1LF_1RC0RG_0LD0RE_0LF1RE_1LA0LC_0RE1RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10095_02 : ~halts (TM_from_str "1RB1LF_1RC0RG_0LD0RE_1LA1RE_1LA0LC_0RE0LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10095_03 : ~halts (TM_from_str "1RB1LF_1RC0RG_0LD0RE_1LA1RE_1LA0LC_0RE1RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10095_04 : ~halts (TM_from_str "1RB1LF_1RC0RG_0LD0RF_---1RE_1LA0LE_1RG1RG_0RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_10095_05 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD0LA_1RE1RF_1LA0RB_0LE0RF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LG_0LD0RA_1LE1LF_1RA0LB_0RE0LF_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_10095_06 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD0LD_1LE1RB_0LA0RF_0LD0RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110101 d1=110010 d1a=11 *)
Lemma sbc7_10095_07 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD0LF_1LE0RA_1LA0LD_0LD1LC_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LG_0LD0RF_1RE0LA_1RA0RD_0RD1RC_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;0;1;0] [1;0;0;1;0;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101011 d1=100101 d1a=1 *)
Lemma sbc7_10095_08 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD0LF_1LE0RA_1LA0RA_0LD1LC_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LG_0LD0RF_1RE0LA_1RA0LA_0RD1RC_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110101 d1=110010 d1a=11 *)
Lemma sbc7_10095_09 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD0LF_1LE0RA_1LA1LC_0LD1LC_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LG_0LD0RF_1RE0LA_1RA1RC_0RD1RC_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;0;1;0] [1;0;0;1;0;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101011 d1=100101 d1a=1 *)
Lemma sbc7_10095_10 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD0LF_1LE0RA_1LA1RA_0LD1LC_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LG_0LD0RF_1RE0LA_1RA1LA_0RD1RC_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10095_11 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD0RB_1LD0LE_1LA1RC_1RA0LE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10095_12 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD0RB_1LE0LE_1LA1RC_1RA0LE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10095_13 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD0RB_1RE0LE_1LA1RC_1RA0LE_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10095_14 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD0RB_1RE0LE_1LA1RC_1RA0LE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.
