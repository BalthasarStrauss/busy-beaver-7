(* SBC7_1892.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1892) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1892_00 : ~halts (TM_from_str "1RB0LC_0RC0LG_1LD1RE_0LE---_1RF0LB_0RC0RF_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1892_01 : ~halts (TM_from_str "1RB0LC_0RC0LG_1LD1RE_0LE---_1RF0LB_0RC0RF_0LA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1892_02 : ~halts (TM_from_str "1RB0LC_0RC0LG_1LD1RE_0LE0RA_0RF1LD_1LA0RB_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_1892_03 : ~halts (TM_from_str "1RB0LC_0RC0LG_1LD1RF_0LE0LB_1RA1LF_0RA0RA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1892_04 : ~halts (TM_from_str "1RB0LC_0RC0LG_1LD1RF_0LE0RB_1RB1LD_0RD1RA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1892_05 : ~halts (TM_from_str "1RB0LC_0RC0LG_1RD0LF_1LE0RB_0RF0LA_0RD1RC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1892_06 : ~halts (TM_from_str "1RB0LC_0RC0LG_1RD0LF_1LE0RB_0RF0LA_0RD1RC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1892_07 : ~halts (TM_from_str "1RB0LC_0RC0LG_1RD0LF_1LE0RB_1RC0LA_0RE1LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1892_08 : ~halts (TM_from_str "1RB0LC_0RC0LG_1RD0LF_1LE0RB_1RC0LA_0RE1RC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1892_09 : ~halts (TM_from_str "1RB0LC_0RC0LG_1RD0LF_1LE0RB_1RC0LA_0RE1RC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_1892_10 : ~halts (TM_from_str "1RB0LC_0RC0LG_1RD0RD_0LE0RA_0RA1LF_1LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RG_1LD0LD_0RE0LA_0LA1RF_1RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_1892_11 : ~halts (TM_from_str "1RB0LC_0RC0LG_1RD0RD_0LE0RD_0RA1LF_1LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RG_1LD0LD_0RE0LD_0LA1RF_1RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_1892_12 : ~halts (TM_from_str "1RB0LC_0RC0RA_0RD0LB_1LE1RC_1LF---_0LG0LE_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LA_0LD0RB_1RE1LC_1RF---_0RG0RE_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_1892_13 : ~halts (TM_from_str "1RB0LC_0RC0RA_0RD0LB_1LE1RC_1LF---_0LG0LE_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LA_0LD0RB_1RE1LC_1RF---_0RG0RE_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_1892_14 : ~halts (TM_from_str "1RB0LC_0RC0RA_0RD0LB_1LE1RC_1LF---_1LG0LE_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LA_0LD0RB_1RE1LC_1RF---_1RG0RE_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;1] 15000%N. Qed.
