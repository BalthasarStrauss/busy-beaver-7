(* SBC7_17919.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17919) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17919_00 : ~halts (TM_from_str "1RB0RD_1LC1RB_1LF1LD_1RE0LC_0RA1RB_0LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LB_1RF1RD_1LE0RC_0LA1LB_0RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17919_01 : ~halts (TM_from_str "1RB0RD_1LC1RB_1LF1LD_1RE0LC_0RA1RB_0LD0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LB_1RF1RD_1LE0RC_0LA1LB_0RD0RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17919_02 : ~halts (TM_from_str "1RB0RD_1LC1RB_1LG1LD_1RE0LC_0RA1LF_---0LE_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LB_1RG1RD_1LE0RC_0LA1RF_---0RE_0RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17919_03 : ~halts (TM_from_str "1RB0RD_1LC1RB_1RA1LD_0RE0LC_1RA0LF_0LG---_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LB_1LA1RD_0LE0RC_1LA0RF_0RG---_1RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17919_04 : ~halts (TM_from_str "1RB0RD_1LC1RB_1RA1LD_0RE0LC_1RA0LF_0LG---_1LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LB_1LA1RD_0LE0RC_1LA0RF_0RG---_1RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17919_05 : ~halts (TM_from_str "1RB0RD_1LC1RB_1RA1LD_0RE0LC_1RA0LF_0LG---_1LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LB_1LA1RD_0LE0RC_1LA0RF_0RG---_1RE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17919_06 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LD0LC_1LA1LF_1RF0RC_0LG0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LE_0RD0RC_1RA1RF_1LF0LC_0RG0RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C A [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17919_07 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LD0LC_1LA1LF_1RF1LA_0LG0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LE_0RD0RC_1RA1RF_1LF1RA_0RG0RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C A [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17919_08 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LD0LC_1RE1LF_0RB0LA_0LE1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LE_0RD0RC_1LE1RF_0LB0RA_0RE1RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D E [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17919_09 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LF0RA_0LE0LG_0RB0LC_1RE1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LE_0RF0LA_0RE0RG_0LB0RC_1LE1RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17919_10 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LF0RA_0LE0LG_0RB0LC_1RE1LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LE_0RF0LA_0RE0RG_0LB0RC_1LE1RD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17919_11 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LF0RA_0LE0LG_0RB0LC_1RG1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LE_0RF0LA_0RE0RG_0LB0RC_1LG1RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17919_12 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LD0LC_1LE1LF_1LA0LG_1RE0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_0RD0RC_1RE1RF_1RA0RG_1LE0RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C A [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17919_13 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LD0LC_1RE1LE_0LF0LA_0RA1RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_0RD0RC_1LE1RE_0RF0RA_0LA1LG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C A [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17919_14 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD1RD_0LA1LE_0LG0LF_0RG---_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LG_0RD1LD_0RA1RE_0RG0RF_0LG---_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
