(* SBC7_19420.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19420) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19420_00 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RD_0LA0LE_0RF---_1RG---_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LD_0RA0RE_0LF---_1LG---_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19420_01 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RD_0LA0LE_0RF---_1RG0RD_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LD_0RA0RE_0LF---_1LG0LD_0LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19420_02 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RD_0LA0RE_0LA0LF_1LG---_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LD_0RA0LE_0RA0RF_1RG---_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19420_03 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RD_0LA1RE_0RF0LB_1RG1LB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LD_0RA1LE_0LF0RB_1LG1RB_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19420_04 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA0LF_0LA0RE_0RG---_1RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA0RF_0RA0LE_0LG---_1LG0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19420_05 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA0LF_0LA0RE_0RG0LB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA0RF_0RA0LE_0LG0RB_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19420_06 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA0RF_0LA0RE_0RB0LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA0LF_0RA0LE_0LB0RG_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19420_07 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA0RF_1LA0RD_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA0LF_1RA0LD_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19420_08 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA0RF_1LA0RF_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA0LF_1RA0LF_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19420_09 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA1LF_0LA0RD_0RF1RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA1RF_0RA0LD_0LF1LG_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19420_10 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA1LG_0LA0RF_0LA0LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA1RG_0RA0LF_0RA0RB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19420_11 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA1LG_0LA0RF_0LA1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA1RG_0RA0LF_0RA1RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19420_12 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA1LG_0LA0RF_0LA1LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA1RG_0RA0LF_0RA1RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19420_13 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA1LG_0LA0RF_0LA1LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA1RG_0RA0LF_0RA1RF_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19420_14 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA1RE_0LA0LF_0RA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA1LE_0RA0RF_0LA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
