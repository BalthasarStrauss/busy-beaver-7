(* SBC7_3974.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3974) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3974_00 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA1RG_1RB0LC_1LD0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA1LG_1LB0RC_1RD0LA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3974_01 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA1RG_1RB0LC_1LD0RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA1LG_1LB0RC_1RD0LB_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3974_02 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA1RG_1RB0LC_1LD0RE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA1LG_1LB0RC_1RD0LE_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3974_03 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA1RG_1RB1RB_1LD0RE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA1LG_1LB1LB_1RD0LE_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_3974_04 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE1LD_1LA0RB_0LF1RD_1LG---_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE1RD_1RA0LB_0RF1LD_1RG---_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B G F (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_3974_05 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE1LD_1LA0RB_1RG1RD_1LG---_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE1RD_1RA0LB_1LG1LD_1RG---_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B G F (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3974_06 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RF0LD_0LE---_1LA1RG_0LG0RA_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LF0RD_0RE---_1RA1LG_0RG0LA_1RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3974_07 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RF0LD_0LE0LC_1LA1RD_0LG0RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LF0RD_0RE0RC_1RA1LD_0RG0LA_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3974_08 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RF0LD_0LE0LD_1LA1RC_0LG0RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LF0RD_0RE0RD_1RA1LC_0RG0LA_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3974_09 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RF0LD_0LE0LD_1LA1RD_0LG0RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LF0RD_0RE0RD_1RA1LD_0RG0LA_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_3974_10 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RF0RD_0LE0RE_0LC---_1LG1RC_1LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_3974_11 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RF0RD_0LE0RE_0LC---_1LG1RC_1LA1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3974_12 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RG0LD_0LE---_1LF1LA_0LC0LE_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LG0RD_0RE---_1RF1RA_0RC0RE_0LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_3974_13 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RG1LD_0RE1RA_1LB1RC_0LE1LF_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3974_14 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LE1RD_1LA0RC_0LC0LA_0RD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_1RE1LD_1RA0LC_0RC0RA_0LD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.
