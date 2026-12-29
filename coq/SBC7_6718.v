(* SBC7_6718.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6718) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_6718_00 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LE0LD_0RD1LC_1RF1RA_0LE1RF_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_6718_01 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LE0LD_0RD1LC_1RF1RA_1RB1RF_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6718_02 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LE0LD_1LA---_1LF0RF_1LA1RG_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RE0RD_1RA---_1RF0LF_1RA1LG_0LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6718_03 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LE0LD_1RE1LC_1RF1RA_0LE1RF_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6718_04 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LE0LD_1RE1LC_1RF1RA_1RB1RF_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_6718_05 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LE0RD_1RA0LC_0RE1LF_1LD---_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RE0LD_1LA0RC_0LE1RF_1RD---_1RC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_6718_06 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LE0RD_1RF1RC_1LD0LC_0LE0RA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=010101 d1a=- *)
Lemma sbc7_6718_07 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LE1LD_1LB0LF_1RF0LB_0RA1RE_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;1;0;1] [0;1;0;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6718_08 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LF0LD_1RE1LC_1RF1RA_0LD1RD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6718_09 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LF0LD_1RE1LC_1RF1RA_0LD1RD_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_6718_10 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LG1LD_0RB---_1LF1RF_0LC0RA_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RG1RD_0LB---_1RF1LF_0RC0LA_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6718_11 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_0LE---_0LF0LF_0RB0LG_0RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6718_12 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_0LE---_0LF0RD_0RB0LG_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6718_13 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_0LE---_0LF0RD_0RB0LG_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6718_14 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_0LE---_0LF1LC_0RB0LG_0RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.
