(* SBC7_9994.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9994) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9994_00 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA1RB_1LE0RC_0LA---_0LG1LE_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_0RA1LB_1RE0LC_0RA---_0RG1RE_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9994_01 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA1RB_1LE0RC_0RF---_0LG0LE_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_0RA1LB_1RE0LC_0LF---_0RG0RE_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9994_02 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA1RD_0RE0LC_1LC0RC_0LD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_0RA1LD_0LE0RC_1RC0LC_0RD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_9994_03 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LD1RC_---1RE_1LA0LG_1LE0LA_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_0RD1LC_---1LE_1RA0RG_1RE0RA_0LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9994_04 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LF1LA_---0RE_1LF1RG_0LA0LG_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9994_05 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LF1LA_---0RE_1LF1RG_0LA1LF_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9994_06 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LF1LA_---0RE_1RC1RG_0LA1LF_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9994_07 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LF1LA_---0RE_1RF1RG_0LA1LF_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010000 d1=010010 d1a=01001 *)
Lemma sbc7_9994_08 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RA0LD_1LE0RC_0LF---_1RC1LG_0RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010000 d1=010010 d1a=01001 *)
Lemma sbc7_9994_09 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RA0LD_1LE0RC_0LF---_1RC1LG_0RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9994_10 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RA1LA_---0RE_1LC1RG_0LA0LG_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9994_11 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RA1LA_---0RE_1LC1RG_0LA1LC_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9994_12 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RA1LA_---0RE_1LC1RG_0LA1LF_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9994_13 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RA1LA_---0RE_1LC1RG_0LA1RC_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9994_14 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RA1LA_---0RE_1LF1RG_0LA0LG_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.
