(* SBC7_3059.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3059) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3059_00 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1RG_0LE1RD_1RA1LA_1RC---_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3059_01 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1RG_0LE1RD_1RA1LA_1RC---_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3059_02 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1RG_0LE1RD_1RA1LA_1RC---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1111 d1a=11 *)
Lemma sbc7_3059_03 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LC1LA_1LE0RA_1LA0LE_0RG0LD_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RC1RA_1RE0LA_1RA0RE_0LG0RD_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;1] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_3059_04 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LC1LA_1LE0RA_1RF0LG_0LD0LC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RC1RA_1RE0LA_1LF0RG_0RD0RC_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_3059_05 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LC1LA_1LE0RA_1RF1LG_0LD0LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RC1RA_1RE0LA_1LF1RG_0RD0RC_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3059_06 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LC1RD_1LG1LE_1LA1LF_---0LG_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RC1LD_1RG1RE_1RA1RF_---0RG_0LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_3059_07 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD---_1LE1LA_0RF1RA_1RG1RF_1LG1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_3059_08 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD---_1LE1LA_0RF1RA_1RG1RF_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3059_09 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0LF_0RE1LE_0LC1RA_0RC1RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110110 d1a=11011 *)
Lemma sbc7_3059_10 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0RE_1LA0LE_0RA0LC_1RG0RA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_3059_11 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0RE_1LA0LE_0RG0LC_0LA0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_3059_12 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0RE_1LA0LE_0RG0LC_0LA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_3059_13 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0RE_1LA0LE_1RG0LC_0LE0RA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3059_14 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0RF_0RE1LE_0LC1RA_0RG---_1LD0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
