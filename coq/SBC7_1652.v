(* SBC7_1652.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1652) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1652_00 : ~halts (TM_from_str "1RB0LB_1LC1LE_0LD1LC_1RA1RF_---1RD_0RA0RG_0LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1001 d1a=101 *)
Lemma sbc7_1652_01 : ~halts (TM_from_str "1RB0LB_1LC1LE_0RE0LD_1LA1LB_1RF1RA_---0RG_1RC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RE_0LE0RD_1RA1RB_1LF1LA_---0LG_1LC1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;0;0;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_1652_02 : ~halts (TM_from_str "1RB0LB_1LC1LE_1LE0RD_0LG0RC_0LF1RA_0LG---_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RE_1RE0LD_0RG0LC_0RF1LA_0RG---_1LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1652_03 : ~halts (TM_from_str "1RB0LB_1LC1LE_1LF1RD_1LA0LD_---1RF_1LD0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RE_1RF1LD_1RA0RD_---1LF_1RD0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1652_04 : ~halts (TM_from_str "1RB0LB_1LC1LE_1LG1RD_1LA0LD_---1RF_1RG0RF_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RE_1RG1LD_1RA0RD_---1LF_1LG0LF_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1652_05 : ~halts (TM_from_str "1RB0LB_1LC1LE_1RA0RD_0LG0RE_1RF0LD_1LA1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RE_1LA0LD_0RG0LE_1LF0RD_1RA1LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1652_06 : ~halts (TM_from_str "1RB0LB_1LC1LE_1RD0RC_1LA1RC_---0LF_1LB0LG_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RE_1LD0LC_1RA1LC_---0RF_1RB0RG_0LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_1652_07 : ~halts (TM_from_str "1RB0LB_1LC1LE_1RD1LC_1LE0RE_0RF1LA_---1RG_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_1652_08 : ~halts (TM_from_str "1RB0LB_1LC1LE_1RF0LD_1LA0RC_---0LC_0RG0RD_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RE_1LF0RD_1RA0LC_---0RC_0LG0LD_0RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_1652_09 : ~halts (TM_from_str "1RB0LB_1LC1LE_1RF0LD_1LA1RG_---1LC_0LE0RD_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RE_1LF0RD_1RA1LG_---1RC_0RE0LD_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1652_10 : ~halts (TM_from_str "1RB0LB_1LC1LF_0LG0RD_1LE1RD_1LB1RC_0LB0LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RF_0RG0LD_1RE1LD_1RB1LC_0RB0RA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1652_11 : ~halts (TM_from_str "1RB0LB_1LC1LF_0LG0RD_1LE1RD_1LB1RC_0LB0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RF_0RG0LD_1RE1LD_1RB1LC_0RB0RA_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_1652_12 : ~halts (TM_from_str "1RB0LB_1LC1LF_0LG1RD_0RC1RE_1LF0RE_1RC0LA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1652_13 : ~halts (TM_from_str "1RB0LB_1LC1LF_0RB0LD_0LE---_0RF0LB_1LA1RG_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RF_0LB0RD_0RE---_0LF0RB_1RA1LG_1RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1652_14 : ~halts (TM_from_str "1RB0LB_1LC1LF_1LA0LD_0LE---_0RF0LB_1LA1RG_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RF_1RA0RD_0RE---_0LF0RB_1RA1LG_1RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
