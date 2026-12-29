(* SBC7_4278.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4278) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_4278_00 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RA1RD_1LE1RF_1LA1LE_0LG---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LC_0LA1LD_1RE1LF_1RA1RE_0RG---_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_4278_01 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RA1RD_1LE1RF_1LA1LE_0LG---_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LC_0LA1LD_1RE1LF_1RA1RE_0RG---_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4278_02 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RA1RD_1RE1RA_1LF---_1LA1LF_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LC_0LA1LD_1LE1LA_1RF---_1RA1RF_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4278_03 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RA1RD_1RE1RA_1LF---_1LA1LF_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LC_0LA1LD_1LE1LA_1RF---_1RA1RF_0RF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_4278_04 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RD1RC_1LE1RA_0LF---_1LC1LA_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4278_05 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RE1RD_1RE1RF_1LD0RA_---1LA_1LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4278_06 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RE1RD_1RE1RF_1LD0RA_---1LA_1LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4278_07 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RE1RD_1RE1RF_1LD0RA_---1LG_1LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4278_08 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RF0RD_0LE---_1RC0LG_1LD1RA_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4278_09 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RF0RD_0LE---_1RC0LG_1LD1RA_0RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_4278_10 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RF1RD_1LE0RF_1LA1LE_1RB---_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LC_0LF1LD_1RE0LF_1RA1RE_1LB---_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4278_11 : ~halts (TM_from_str "1RB0LG_0LC0RC_1LD0RC_0RE0LF_1LF1RC_1LA---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LC_1RD0LC_0LE0RF_1RF1LC_1RA---_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4278_12 : ~halts (TM_from_str "1RB0LG_0LC0RC_1LD0RC_0RE0LF_1LF1RC_1LA---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LC_1RD0LC_0LE0RF_1RF1LC_1RA---_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4278_13 : ~halts (TM_from_str "1RB0LG_0LC0RC_1LD0RC_0RE0LF_1LF1RC_1LA---_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LC_1RD0LC_0LE0RF_1RF1LC_1RA---_0RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4278_14 : ~halts (TM_from_str "1RB0LG_0LC0RC_1LE0RD_1RC1RG_1LA0LF_1RA---_0RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
