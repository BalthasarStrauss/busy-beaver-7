(* SBC7_924.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 924) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_924_00 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RE_1LB1LD_1RF1RD_0RA0RG_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_924_01 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RE_1LC0LB_1LF0RB_1RF1RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LE_1RC0RB_1RF0LB_1LF1LG_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_924_02 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RE_1LC0LB_1LF0RB_1RF1RG_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LE_1RC0RB_1RF0LB_1LF1LG_1LB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_924_03 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RE_1LC0LB_1LF0RB_1RG0RA_1RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LE_1RC0RB_1RF0LB_1LG0LA_1LC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_924_04 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RE_1LC0LB_1LF0RB_1RG1RA_1RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LE_1RC0RB_1RF0LB_1LG1LA_1LC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_924_05 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RE_1LC0LB_1LG0RF_1RC1RG_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LE_1RC0RB_1RG0LF_1LC1LG_1LF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_924_06 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RE_1LF0RB_1LA0RB_1LB0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LE_1RF0LB_1RA0LB_1RB0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_924_07 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RE_1LF0RB_1RC1LB_1LB0LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LE_1RF0LB_1LC1RB_1RB0RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_924_08 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RE_1LF0RB_1RC1LE_1LB0LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LE_1RF0LB_1LC1RE_1RB0RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_924_09 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RE_1LF0RE_1RC1LB_1LB0LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LE_1RF0LE_1LC1RB_1RB0RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_924_10 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RE_1LF0RE_1RC1LE_1LB0LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LE_1RF0LE_1LC1RE_1RB0RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_924_11 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RE_1LF1LE_1RC0LA_1LC0LG_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LE_1RF1RE_1LC0RA_1RC0RG_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_924_12 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RF_0LG1LE_1LF---_0LD0RC_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F F C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_924_13 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RF_1LC0LE_1RC1LG_0RE1RB_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LF_1RC0RE_1LC1RG_0LE1LB_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_924_14 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RF_1LC0LE_1RC1LG_0RE1RE_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LF_1RC0RE_1LC1RG_0LE1LE_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.
