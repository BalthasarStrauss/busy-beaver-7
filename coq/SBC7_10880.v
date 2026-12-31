(* SBC7_10880.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10880) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10880_00 : ~halts (TM_from_str "1RB1RC_0LC0RA_0LF1RD_1LE0LG_1RB0LF_1LD0RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LA_0RF1LD_1RE0RG_1LB0RF_1RD0LE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_10880_01 : ~halts (TM_from_str "1RB1RC_0LC0RA_0RE0LD_1LE1LB_0RF1LB_1LG1LF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LA_0LE0RD_1RE1RB_0LF1RB_1RG1RF_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=- *)
Lemma sbc7_10880_02 : ~halts (TM_from_str "1RB1RC_0LC0RA_0RF0LD_0LE---_1RC1LB_1LD0RG_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LA_0LF0RD_0RE---_1LC1RB_1RD0LG_1RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10880_03 : ~halts (TM_from_str "1RB1RC_0LC0RA_0RF0LD_0LE---_1RC1LB_1LD1RG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LA_0LF0RD_0RE---_1LC1RB_1RD1LG_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=- *)
Lemma sbc7_10880_04 : ~halts (TM_from_str "1RB1RC_0LC0RA_0RF0LD_0LE---_1RC1LB_1LD1RG_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LA_0LF0RD_0RE---_1LC1RB_1RD1LG_0LA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10880_05 : ~halts (TM_from_str "1RB1RC_0LC0RA_0RF0LD_0LE---_1RC1LB_1LG0RG_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LA_0LF0RD_0RE---_1LC1RB_1RG0LG_0RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10880_06 : ~halts (TM_from_str "1RB1RC_0LC0RA_0RF0LD_0LE1LG_1RC1LB_1LD0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LA_0LF0RD_0RE1RG_1LC1RB_1RD0LD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10880_07 : ~halts (TM_from_str "1RB1RC_0LC0RA_0RF0LD_0LE1LG_1RC1LB_1LD0RD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LA_0LF0RD_0RE1RG_1LC1RB_1RD0LD_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_10880_08 : ~halts (TM_from_str "1RB1RC_0LC0RA_0RF0LD_1LE1LB_0LF1LB_0RG---_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LA_0LF0RD_1RE1RB_0RF1RB_0LG---_1RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_10880_09 : ~halts (TM_from_str "1RB1RC_0LC0RA_0RF0LD_1LE1LB_1LA1LB_0RG---_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LA_0LF0RD_1RE1RB_1RA1RB_0LG---_1RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_10880_10 : ~halts (TM_from_str "1RB1RC_0LC0RA_0RF0LD_1LE1LB_1LA1LB_0RG---_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LA_0LF0RD_1RE1RB_1RA1RB_0LG---_1RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10880_11 : ~halts (TM_from_str "1RB1RC_0LC0RA_0RG0LD_0LE---_1RF1LB_0RG1LB_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LA_0LG0RD_0RE---_1LF1RB_0LG1RB_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10880_12 : ~halts (TM_from_str "1RB1RC_0LC0RA_0RG0LD_0LE---_1RF1LB_0RG1RD_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LA_0LG0RD_0RE---_1LF1RB_0LG1LD_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10880_13 : ~halts (TM_from_str "1RB1RC_0LC0RA_0RG0LD_0LE1LF_1RF1LB_0RG---_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LA_0LG0RD_0RE1RF_1LF1RB_0LG---_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_10880_14 : ~halts (TM_from_str "1RB1RC_0LC0RA_0RG0LD_1LE1LB_0RF1LB_1LA1LF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LA_0LG0RD_1RE1RB_0LF1RB_1RA1RF_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.
