(* SBC7_6356.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6356) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_6356_00 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RA0LD_1LE1RA_1LB1LG_0RA1RE_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_1LA0RD_1RE1LA_1RB1RG_0LA1LE_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_6356_01 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RA0LD_1RA1LG_---1RF_1RB0RD_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_6356_02 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RA1LD_0LE0LG_1LB0RC_1LG1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_1LA1RD_0RE0RG_1RB0LC_1RG1LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6356_03 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RA1LD_1LE0LB_0RD1RG_1RE0LC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000010 d1=001010 d1a=001 *)
Lemma sbc7_6356_04 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RC0LD_1LE0LC_1RA1LG_1RE---_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_1LC0RD_1RE0RC_1LA1RG_1LE---_0RD0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;0;1;0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6356_05 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RE0RD_1RG1RC_1RF0LB_0LB0RA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_6356_06 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RF0LD_1LA0RB_---0LB_1LE1RG_0RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_6356_07 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RF0LD_1LA0RB_---0LB_1LG1RG_0RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_6356_08 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RF0LD_1LA0RG_---0LB_1LE1RG_0RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_6356_09 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RF0LD_1LA0RG_---0LB_1LE1RG_0RC1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_6356_10 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RF0LD_1LA0RG_---0LB_1LG1RG_0RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_6356_11 : ~halts (TM_from_str "1RB0RF_1LC1LF_0LD0LC_1RE1LB_0RA0LB_0LD0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RF_0RD0RC_1LE1RB_0LA0RB_0RD0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6356_12 : ~halts (TM_from_str "1RB0RF_1LC1LF_0LD1LC_1RD1RE_0LA0RA_0RG1RE_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6356_13 : ~halts (TM_from_str "1RB0RF_1LC1LF_0LE0RD_0LC1RC_1RF1LD_0RA0RG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_6356_14 : ~halts (TM_from_str "1RB0RF_1LC1LF_0LE1LD_0LE---_0RA1LF_0LG0LG_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RF_0RE1RD_0RE---_0LA1RF_0RG0RG_1LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0] 15000%N. Qed.
