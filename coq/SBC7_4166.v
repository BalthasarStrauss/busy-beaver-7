(* SBC7_4166.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4166) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4166_00 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RG_1RE0LG_0LA---_1LA1RF_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4166_01 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RG_1RE0RD_0LA---_1LA1RF_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4166_02 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RG_1RE0RD_0LA---_1LA1RF_0RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4166_03 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RG_1RE1LA_0LA---_1LA1RF_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4166_04 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RG_1RE1LA_0LA---_1LA1RF_0RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4166_05 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RG_1RE1LA_0LD---_1LA1RF_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4166_06 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RG_1RE1LA_0LD---_1LA1RF_0RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4166_07 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RG_1RE1LG_0LA---_1LA1RF_0RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4166_08 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RG_1RE1RE_0LA---_1LA1RF_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4166_09 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RG_1RE1RE_0LA---_1LA1RF_0RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_4166_10 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD1LB_0RE0RA_1LD1RE_0LG1LD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110 d1=100 d1a=- *)
Lemma sbc7_4166_11 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD1RA_0LE---_1LA1LF_1LD1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD1LA_0RE---_1RA1RF_1RD1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [1;0;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110 d1=100 d1a=- *)
Lemma sbc7_4166_12 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD1RA_0LE---_1LA1LF_1RF1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD1LA_0RE---_1RA1RF_1LF1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [1;0;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4166_13 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD1RD_1LE0RG_---1LA_0LC0LG_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4166_14 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD1RE_0LE1RG_0RB1RF_1LA0LE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
