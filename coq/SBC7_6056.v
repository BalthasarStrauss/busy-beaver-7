(* SBC7_6056.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6056) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6056_00 : ~halts (TM_from_str "1RB0RE_1RC0LE_1LD---_1RF1LA_0RF1LD_1LA0RG_1RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_6056_01 : ~halts (TM_from_str "1RB0RE_1RC0LE_1LD0LG_1LF1RA_0RD0RF_0LG---_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011101 d1=001001 d1a=- *)
Lemma sbc7_6056_02 : ~halts (TM_from_str "1RB0RE_1RC0LE_1LD0RF_1RD0LE_1LG0RF_1RA---_0LD1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6056_03 : ~halts (TM_from_str "1RB0RE_1RC0LE_1RD---_1LE1RA_1RG1LF_0LD1LA_1RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_6056_04 : ~halts (TM_from_str "1RB0RE_1RC0LE_1RD---_1RE1RC_1LF0LG_0RB1LA_0LA1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6056_05 : ~halts (TM_from_str "1RB0RE_1RC0LE_1RD0LA_1LB0RF_0LG1LD_0RB0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6056_06 : ~halts (TM_from_str "1RB0RE_1RC0LE_1RD0LF_1LE0RG_0RD0LC_1LC0LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6056_07 : ~halts (TM_from_str "1RB0RE_1RC0LE_1RD0LF_1LE0RG_0RD0LF_1LC0LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6056_08 : ~halts (TM_from_str "1RB0RE_1RC0LE_1RD0LG_0LB---_1LF1LB_1RG0LE_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_6056_09 : ~halts (TM_from_str "1RB0RE_1RC0LE_1RD0LG_0LB---_1LF1LB_1RG1RE_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_6056_10 : ~halts (TM_from_str "1RB0RE_1RC0LE_1RD0RC_1LB1LG_1RC1LF_0RF0LD_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6056_11 : ~halts (TM_from_str "1RB0RE_1RC0LF_0LD---_1RE0LE_0RG1LF_0RB0RA_1LC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_6056_12 : ~halts (TM_from_str "1RB0RE_1RC0LF_0LD0LG_---1LE_1RA1LF_0LG0LC_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RF_0RD0RG_---1RE_1LA1RF_0RG0RC_1RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_6056_13 : ~halts (TM_from_str "1RB0RE_1RC0LF_0LD0LG_---1LE_1RA1LF_0LG0LC_1RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RF_0RD0RG_---1RE_1LA1RF_0RG0RC_1LC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_6056_14 : ~halts (TM_from_str "1RB0RE_1RC0LF_0LD0RA_0RB1RE_1LB0RG_0LE1LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.
