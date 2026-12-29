(* SBC7_3600.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3600) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_3600_00 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LA0RD_0LC1RE_1LF0RA_1RF0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_1RA0LD_0RC1LE_1RF0LA_1LF0RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3600_01 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LA0RD_1LA1LE_0LF---_1LB1LG_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_1RA0LD_1RA1RE_0RF---_1RB1RG_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3600_02 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LA1RD_0LA1LA_1LF---_1LB0LD_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_1RA1LD_0RA1RA_1RF---_1RB0RD_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3600_03 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LD0LC_0LE1LE_0LF0LB_0RG---_1RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_1RD0RC_0RE1RE_0RF0RB_0LG---_1LA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3600_04 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LD0LC_0LE1LE_0RF0LB_0LG---_1RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_1RD0RC_0RE1RE_0LF0RB_0RG---_1LA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3600_05 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LD0LC_0LE1LE_1LF0LB_1RE---_1RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_1RD0RC_0RE1RE_1RF0RB_1LE---_1LA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3600_06 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LD0LC_0LE1LE_1RF0LB_1RB---_1RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_1RD0RC_0RE1RE_1LF0RB_1LB---_1LA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_3600_07 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LD0LC_1RA1RC_---1LF_0LG0LB_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_1RD0RC_1LA1LC_---1RF_0RG0RB_1LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3600_08 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LE0LD_1RE0LA_0RF0RB_0LA1RD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3600_09 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LF1RD_0LA1RE_1LF0RA_1RE0LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3600_10 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LF1RD_0LF1RE_1LF0RA_1RE0LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3600_11 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RA0LD_1LC1LB_1RA1RF_1RC---_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3600_12 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RA0LD_1LC1LB_1RA1RF_1RC---_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3600_13 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RA0LD_1LE1LB_1RA1RF_1RC---_0RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3600_14 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RA0LD_1LE1LB_1RA1RF_1RC---_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.
