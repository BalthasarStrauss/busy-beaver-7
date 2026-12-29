(* SBC7_925.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 925) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_925_00 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RF_1LF1LE_1LB0LD_1RG1RF_1RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_925_01 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RG_1LE0LB_1LF1LA_1LC1LC_1RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LG_1RE0RB_1RF1RA_1RC1RC_1LC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=101001 d1a=101 *)
Lemma sbc7_925_02 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1LE_1LA1LC_0LC0LF_1RB1RG_1LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RB1RE_1RA1RC_0RC0RF_1LB1LG_1RG0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [1;0;1;0;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_925_03 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RA_0LE1LD_1RE1RF_0LC0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_925_04 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RE_1LB1LD_0LG1RF_1RG0RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_925_05 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RE_1LB1LD_1RB1RF_1RG0RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_925_06 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RE_1LC0LB_1RG0LF_0RB0RF_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LE_1RC0RB_1LG0RF_0LB0LF_0RG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_925_07 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RE_1LC0LB_1RG0LF_0RB0RF_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LE_1RC0RB_1LG0RF_0LB0LF_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_925_08 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RE_1LC0LB_1RG0LF_0RB0RF_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LE_1RC0RB_1LG0RF_0LB0LF_1LB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_925_09 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RE_1LC0LB_1RG1LF_1RC0RF_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LE_1RC0RB_1LG1RF_1LC0LF_0RG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_925_10 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RE_1LC0LB_1RG1LF_1RC0RF_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LE_1RC0RB_1LG1RF_1LC0LF_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_925_11 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RE_1LC0LB_1RG1LF_1RC0RF_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LE_1RC0RB_1LG1RF_1LC0LF_1LB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_925_12 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RE_1LC0LB_1RG1LF_1RC0RF_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LE_1RC0RB_1LG1RF_1LC0LF_1LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_925_13 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RE_1LC0LB_1RG1LF_1RC0RF_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LE_1RC0RB_1LG1RF_1LC0LF_1LF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_925_14 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RE_1LF0RB_0LD1RE_1LB0LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LE_1RF0LB_0RD1LE_1RB0RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
