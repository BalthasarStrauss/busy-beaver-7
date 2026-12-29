(* SBC7_4039.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4039) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_4039_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_1LA1RG_1LD1RE_1LC0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_1RA1LG_1RD1LE_1RC0LA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4039_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0RD_---0RB_1RF1RC_1LA0LG_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4039_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0RD_---0RB_1RG1RC_1LA0RG_0LE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4039_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0RD_---0RB_1RG1RC_1LA1RC_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4039_04 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0RD_---0RB_1RG1RC_1LA1RC_1RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4039_05 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0RD_---0RB_1RG1RC_1LA1RC_1RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4039_06 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0RD_---0RB_1RG1RC_1LA1RC_1RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4039_07 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0RD_---0RB_1RG1RC_1LA1RF_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4039_08 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0RD_---0RB_1RG1RC_1LA1RF_1RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4039_09 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0RD_---0RB_1RG1RC_1LA1RF_1RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4039_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0RD_---0RB_1RG1RC_1LA1RF_1RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4039_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0RD_---0RB_1RG1RC_1LA1RG_0LE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4039_12 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0RD_---0RB_1RG1RF_1LA1RC_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4039_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0RD_---0RB_1RG1RF_1LA1RC_1RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4039_14 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0RD_---0RB_1RG1RF_1LA1RC_1RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
