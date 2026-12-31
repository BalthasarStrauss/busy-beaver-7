(* SBC7_19714.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19714) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19714_00 : ~halts (TM_from_str "1RB1LE_0RC0RA_0LD0LG_1LE0LF_1RB1LC_0RC0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LA_0RD0RG_1RE0RF_1LB1RC_0LC0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19714_01 : ~halts (TM_from_str "1RB1LE_0RC0RA_0LD0LG_1LE0LF_1RB1LC_1LE0RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LA_0RD0RG_1RE0RF_1LB1RC_1RE0LE_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_19714_02 : ~halts (TM_from_str "1RB1LE_0RC0RA_0RD1LC_1LE0LA_1LF0RA_1LB1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LA_0LD1RC_1RE0RA_1RF0LA_1RB1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F D [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_19714_03 : ~halts (TM_from_str "1RB1LE_0RC0RA_0RD1LC_1LE0LA_1LF1LF_1LB1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LA_0LD1RC_1RE0RA_1RF1RF_1RB1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F D [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_19714_04 : ~halts (TM_from_str "1RB1LE_0RC0RA_0RD1LC_1LE0LA_1RA1LF_1LB1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LA_0LD1RC_1RE0RA_1LA1RF_1RB1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F D [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19714_05 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD---_1LA0RE_0RF0LB_0LB1RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19714_06 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD---_1LA0RE_0RF0LB_1LD1RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19714_07 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD---_1LA0RE_0RF0LB_1RD1RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19714_08 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD---_1LA0RE_0RF0LE_0LB1RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19714_09 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD---_1LA0RE_0RF0LE_1LD1RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19714_10 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD---_1LA0RE_0RF1LD_0LB1RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19714_11 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD0RE_0LA0RD_1LF0RD_0LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LA_1RD0LE_0RA0LD_1RF0LD_0RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19714_12 : ~halts (TM_from_str "1RB1LE_0RC0RA_1RD---_1LA0RE_0RF0LE_1LD1RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19714_13 : ~halts (TM_from_str "1RB1LE_0RC0RA_1RD0LF_0LA1RA_0RF---_1LC1RG_1LC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19714_14 : ~halts (TM_from_str "1RB1LE_0RC0RA_1RD0LG_0RE1LD_1RF1LA_0LC0RB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A B [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
