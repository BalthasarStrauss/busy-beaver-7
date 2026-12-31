(* SBC7_10136.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10136) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10136_00 : ~halts (TM_from_str "1RB1LG_0LC0LB_0LA1RD_0LE---_0RF1RE_0RG1LA_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RB_0RA1LD_0RE---_0LF1LE_0LG1RA_1RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10136_01 : ~halts (TM_from_str "1RB1LG_0LC0LB_0LA1RD_0RE---_0LF0RC_0RG0RB_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RB_0RA1LD_0LE---_0RF0LC_0LG0LB_1RF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10136_02 : ~halts (TM_from_str "1RB1LG_0LC0LB_0LA1RD_0RE---_0RF1LA_1LB0RC_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RB_0RA1LD_0LE---_0LF1RA_1RB0LC_0RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10136_03 : ~halts (TM_from_str "1RB1LG_0LC0LB_0LA1RD_0RE---_0RF1LA_1LB0RC_0LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RB_0RA1LD_0LE---_0LF1RA_1RB0LC_0RE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10136_04 : ~halts (TM_from_str "1RB1LG_0LC0LB_0LA1RD_0RE---_0RF1LA_1LB0RC_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RB_0RA1LD_0LE---_0LF1RA_1RB0LC_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_10136_05 : ~halts (TM_from_str "1RB1LG_0LC0LB_0LA1RD_0RE---_0RF1LA_1LB0RC_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RB_0RA1LD_0LE---_0LF1RA_1RB0LC_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10136_06 : ~halts (TM_from_str "1RB1LG_0LC0LB_0LA1RD_0RE---_0RF1LA_1LB0RC_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RB_0RA1LD_0LE---_0LF1RA_1RB0LC_0RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10136_07 : ~halts (TM_from_str "1RB1LG_0LC0LB_0LA1RD_0RE---_0RF1LA_1LB0RC_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RB_0RA1LD_0LE---_0LF1RA_1RB0LC_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10136_08 : ~halts (TM_from_str "1RB1LG_0LC0LB_0LA1RD_0RE---_0RF1LA_1LB0RC_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RB_0RA1LD_0LE---_0LF1RA_1RB0LC_1RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10136_09 : ~halts (TM_from_str "1RB1LG_0LC0LB_0LA1RD_0RE---_0RF1LA_1LB0RC_1LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RB_0RA1LD_0LE---_0LF1RA_1RB0LC_1RB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10136_10 : ~halts (TM_from_str "1RB1LG_0LC0LB_0LA1RD_0RE---_0RF1LA_1LB0RC_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RB_0RA1LD_0LE---_0LF1RA_1RB0LC_1RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10136_11 : ~halts (TM_from_str "1RB1LG_0LC0LB_0LA1RD_0RE---_0RF1LA_1LB0RC_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RB_0RA1LD_0LE---_0LF1RA_1RB0LC_1LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10136_12 : ~halts (TM_from_str "1RB1LG_0LC0LB_0LA1RD_0RE---_0RF1LA_1LB0RC_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RB_0RA1LD_0LE---_0LF1RA_1RB0LC_1LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10136_13 : ~halts (TM_from_str "1RB1LG_0LC0LB_0LA1RD_0RE---_1LF0RC_0RG0RB_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RB_0RA1LD_0LE---_1RF0LC_0LG0LB_1RF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10136_14 : ~halts (TM_from_str "1RB1LG_0LC0LB_0LA1RD_0RE---_1LF1LA_0RF0RG_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RB_0RA1LD_0LE---_1RF1RA_0LF0LG_1RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
