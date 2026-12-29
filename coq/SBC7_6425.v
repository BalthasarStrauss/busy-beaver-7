(* SBC7_6425.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6425) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_6425_00 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RE_1LC0LB_1RA1LA_0LE0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RD_1RB1LE_1RC0RB_1LA1RA_0RE0LG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_6425_01 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RE_1LC0LB_1RA1LA_0RG0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RD_1RB1LE_1RC0RB_1LA1RA_0LG0LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_6425_02 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RE_1LC0LB_1RA1LA_1RB0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RD_1RB1LE_1RC0RB_1LA1RA_1LB0LG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_6425_03 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RE_1LC0LB_1RA1LA_1RG0RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RD_1RB1LE_1RC0RB_1LA1RA_1LG0LB_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_6425_04 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RE_1LC0LB_1RA1LA_1RG0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RD_1RB1LE_1RC0RB_1LA1RA_1LG0LG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_6425_05 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RE_1LC0LB_1RA1LF_0LE0RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RD_1RB1LE_1RC0RB_1LA1RF_0RE0LG_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0100 d1a=0101 *)
Lemma sbc7_6425_06 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RE_1LC0LB_1RA1LF_1RB0RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RD_1RB1LE_1RC0RB_1LA1RF_1LB0LG_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_6425_07 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RE_1LC0LB_1RG0LA_0RB---_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RD_1RB1LE_1RC0RB_1LG0RA_0LB---_0RG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_6425_08 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RE_1LC0LB_1RG0LA_0RB---_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RD_1RB1LE_1RC0RB_1LG0RA_0LB---_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_6425_09 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RE_1LC0LB_1RG0LA_0RB---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RD_1RB1LE_1RC0RB_1LG0RA_0LB---_1LB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_6425_10 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RE_1LC0LB_1RG1LA_---0RB_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RD_1RB1LE_1RC0RB_1LG1RA_---0LB_0RG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_6425_11 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RE_1LC0LB_1RG1LA_---0RB_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RD_1RB1LE_1RC0RB_1LG1RA_---0LB_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_6425_12 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RE_1LC0LB_1RG1LA_---0RB_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RD_1RB1LE_1RC0RB_1LG1RA_---0LB_1LB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_6425_13 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RE_1LF1LC_---1LA_1LG1RG_1RG0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6425_14 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RE_1RF1LB_0LA---_1LG1RA_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
