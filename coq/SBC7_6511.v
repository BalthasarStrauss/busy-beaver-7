(* SBC7_6511.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6511) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6511_00 : ~halts (TM_from_str "1RB0RG_0LC0RA_0RF0LD_0LE1LG_1RC1LB_1LD0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LA_0LF0RD_0RE1RG_1LC1RB_1RD0LD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111010 d1=101010 d1a=- *)
Lemma sbc7_6511_01 : ~halts (TM_from_str "1RB0RG_0LC0RA_1LA1LD_0LE---_1LF1LE_0LC0RE_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LA_1RA1RD_0RE---_1RF1RE_0RC0LE_1RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A F D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;1;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111010 d1=101010 d1a=- *)
Lemma sbc7_6511_02 : ~halts (TM_from_str "1RB0RG_0LC0RA_1LA1LD_0LE---_1LF1LE_0LC1LF_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LA_1RA1RD_0RE---_1RF1RE_0RC1RF_1RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A F D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;1;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101110 d1=101010 d1a=- *)
Lemma sbc7_6511_03 : ~halts (TM_from_str "1RB0RG_0LC0RA_1LD1LC_0RD1LE_0LF---_1LA1LB_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LA_1RD1RC_0LD1RE_0RF---_1RA1RB_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101110 d1=101010 d1a=- *)
Lemma sbc7_6511_04 : ~halts (TM_from_str "1RB0RG_0LC0RA_1LE0LD_1RC---_0LF1LE_1LA1LB_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LA_1RE0RD_1LC---_0RF1RE_1RA1RB_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6511_05 : ~halts (TM_from_str "1RB0RG_0LC0RA_1LE0RD_1LB0LB_1RB0LF_1LC0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LA_1RE0LD_1RB0RB_1LB0RF_1RC0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6511_06 : ~halts (TM_from_str "1RB0RG_0LC0RA_1LE0RD_1LB0LB_1RB0LF_1LC0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LA_1RE0LD_1RB0RB_1LB0RF_1RC0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6511_07 : ~halts (TM_from_str "1RB0RG_0LC0RA_1LE0RD_1LB0LB_1RF0LF_1LC0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LA_1RE0LD_1RB0RB_1LF0RF_1RC0LA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101110 d1=101010 d1a=- *)
Lemma sbc7_6511_08 : ~halts (TM_from_str "1RB0RG_0LC0RA_1LE1LD_1LE---_0LF0RC_1LA1LB_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LA_1RE1RD_1RE---_0RF0LC_1RA1RB_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101110 d1=101010 d1a=- *)
Lemma sbc7_6511_09 : ~halts (TM_from_str "1RB0RG_0LC0RA_1LE1LD_1LE---_0LF1LE_1LA1LB_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LA_1RE1RD_1RE---_0RF1RE_1RA1RB_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101110 d1=101010 d1a=- *)
Lemma sbc7_6511_10 : ~halts (TM_from_str "1RB0RG_0LC0RA_1LE1LD_1RE---_0LF1LE_1LA1LB_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LA_1RE1RD_1LE---_0RF1RE_1RA1RB_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6511_11 : ~halts (TM_from_str "1RB0RG_0LC0RA_1LE1RD_1RE---_1RC0LF_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6511_12 : ~halts (TM_from_str "1RB0RG_0LC0RA_1RD0LD_0RE1LB_1LB1RF_1RD0LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6511_13 : ~halts (TM_from_str "1RB0RG_0LC0RA_1RD0LD_0RE1LB_1LB1RF_1RD0LD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6511_14 : ~halts (TM_from_str "1RB0RG_0LC0RA_1RD0LD_0RE1LB_1LB1RF_1RD0RB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
