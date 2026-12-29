(* SBC7_3648.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3648) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3648_00 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RF_1LE1LA_1RB0LD_0RG1RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD1LF_1RE1RA_1LB0RD_0LG1LF_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_3648_01 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RF_1LE1LA_1RB0LD_1LD0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD1LF_1RE1RA_1LB0RD_1RD0LG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_3648_02 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RF_1LE1LA_1RB0LD_1LD0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD1LF_1RE1RA_1LB0RD_1RD0LG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_3648_03 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RF_1LE1LA_1RB0LD_1LD1RG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD1LF_1RE1RA_1LB0RD_1RD1LG_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_3648_04 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RF_1LE1LA_1RB0LD_1LD1RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD1LF_1RE1RA_1LB0RD_1RD1LG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3648_05 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RF_1RA1LD_0RB0LD_0RG0RB_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3648_06 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RF_1RA1LD_0RG0LD_0RG0RB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=011100 d1a=01 *)
Lemma sbc7_3648_07 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0LD_0RE1LG_0LF0LF_1LA0LC_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [0;1;1;1;0;0] [0;0;1;0;0;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3648_08 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0LD_1LE1RB_1LA0LF_0RE1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0RD_1RE1LB_1RA0RF_0LE1RG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_3648_09 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0LG_0LE1RA_1LA1LF_1RB1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0RG_0RE1LA_1RA1RF_1LB1RG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_3648_10 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0LG_0LE1RF_1LA1LF_1RB1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0RG_0RE1LF_1RA1RF_1LB1RG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_3648_11 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0LG_1LD1RA_1LA1LF_1RB1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0RG_1RD1LA_1RA1RF_1LB1RG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_3648_12 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RB_0RE1LC_0LF0LF_1LA0LG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_3648_13 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RB_0RE1LC_0LF0LF_1LA1LG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_3648_14 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RB_0RE1LC_1LD0LF_1LA1LG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.
