(* SBC7_5556.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5556) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5556_00 : ~halts (TM_from_str "1RB0RD_0RC0LE_1RD1RE_0RE1LG_1LF1RC_0LC0RB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5556_01 : ~halts (TM_from_str "1RB0RD_0RC0LF_0LD---_0RE0LF_1LA0RF_1RA1LG_1RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5556_02 : ~halts (TM_from_str "1RB0RD_0RC0LF_0LD---_0RE1RA_1LA0RF_1RA1LG_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5556_03 : ~halts (TM_from_str "1RB0RD_0RC0LF_0LD---_0RE1RA_1LA1RE_---1LG_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5556_04 : ~halts (TM_from_str "1RB0RD_0RC0LF_0LD---_0RE1RA_1LA1RE_1RE1LG_1RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5556_05 : ~halts (TM_from_str "1RB0RD_0RC0LF_0LD---_0RE1RA_1LA1RF_1LA1LG_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5556_06 : ~halts (TM_from_str "1RB0RD_0RC0LF_0LD---_1LE0RG_0RG0RF_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5556_07 : ~halts (TM_from_str "1RB0RD_0RC0LF_0LD---_1LE0RG_0RG1RB_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1110 d1a=- *)
Lemma sbc7_5556_08 : ~halts (TM_from_str "1RB0RD_0RC0LF_0RD1RE_1LE0RG_1LA1RA_0LA1LF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RF_0LD1LE_1RE0LG_1RA1LA_0RA1RF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1110 d1a=- *)
Lemma sbc7_5556_09 : ~halts (TM_from_str "1RB0RD_0RC0LF_0RD1RE_1LE1RG_1LA1RA_0LA1LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RF_0LD1LE_1RE1LG_1RA1LA_0RA1RF_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5556_10 : ~halts (TM_from_str "1RB0RD_0RC0LF_1LD---_0LE0RG_1RC0RA_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5556_11 : ~halts (TM_from_str "1RB0RD_0RC0LF_1LD---_0LE0RG_1RC1LF_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5556_12 : ~halts (TM_from_str "1RB0RD_0RC0LF_1LD---_1LE0RG_0RG0RF_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5556_13 : ~halts (TM_from_str "1RB0RD_0RC0LF_1LD---_1LE0RG_0RG1RB_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_5556_14 : ~halts (TM_from_str "1RB0RD_0RC0LF_1LD0LF_0LE0RF_1LB0LE_1RG0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RF_1RD0RF_0RE0LF_1RB0RE_1LG0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.
