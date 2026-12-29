(* SBC7_7127.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7127) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7127_00 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LG1LD_1LE---_1LF0RF_0LB0LD_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1RG1RD_1RE---_1RF0LF_0RB0RD_0LA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7127_01 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LG1LD_1LE---_1LF0RF_0LB0LD_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1RG1RD_1RE---_1RF0LF_0RB0RD_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_7127_02 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RA0RD_1RF0LE_1LD0RB_1RC0LC_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_7127_03 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RA0RD_1RF0LE_1LD1RC_1RC0LC_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_7127_04 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RA1LD_0LE---_1LF0LE_0LB0LD_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1LA1RD_0RE---_1RF0RE_0RB0RD_0LA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_7127_05 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RA1LD_0LE---_1LF1LE_0LB0LD_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1LA1RD_0RE---_1RF1RE_0RB0RD_0LA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7127_06 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RA1LD_1LE---_1LF0RF_0LB0LD_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1LA1RD_1RE---_1RF0LF_0RB0RD_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7127_07 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RA1LD_1LE---_1LF0RF_0LG0LD_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1LA1RD_1RE---_1RF0LF_0RG0RD_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7127_08 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RB0LD_1LE---_0LF0LF_0LB0RD_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1LB0RD_1RE---_0RF0RF_0RB0LD_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7127_09 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RB0LD_1LE---_0LF0LF_0LB0RD_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1LB0RD_1RE---_0RF0RF_0RB0LD_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7127_10 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RB0LD_1LE---_0LF0LF_0LB1RD_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1LB0RD_1RE---_0RF0RF_0RB1LD_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7127_11 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RB0LD_1LE---_0LF0LF_0LB1RD_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1LB0RD_1RE---_0RF0RF_0RB1LD_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7127_12 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RB0LD_1LE---_1RE0LF_0LB1RD_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1LB0RD_1RE---_1LE0RF_0RB1LD_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7127_13 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RB1LD_1LE---_1LF0RF_0LG0LD_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1LB1RD_1RE---_1RF0LF_0RG0RD_1RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_7127_14 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RB1LD_1LE0LD_1LF0RD_1LB0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1LB1RD_1RE0RD_1RF0LD_1RB0RA_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G E A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.
