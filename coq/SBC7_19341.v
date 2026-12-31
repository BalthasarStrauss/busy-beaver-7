(* SBC7_19341.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19341) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19341_00 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LG1RA_0RF0RE_0RD1RD_0RG0LB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19341_01 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LG1RA_0RF0RE_0RD1RD_0RG0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19341_02 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LG1RA_0RG0RE_0RF1RD_0RD0LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19341_03 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LD1LA_0RF0RE_0RD1RD_0RG0LB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19341_04 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LD1LA_0RF0RE_0RD1RD_1RG0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19341_05 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LD1RA_0RF0RE_0RD1RD_0RG0LB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19341_06 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LE1LA_0RG0RE_0RF1RD_0RD0LG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19341_07 : ~halts (TM_from_str "1RB1LA_1LC1RD_1RB0LB_1RA1RE_---1RF_0RC0RG_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D E [1] [1] [1;1;1] [1] [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19341_08 : ~halts (TM_from_str "1RB1LA_1LC1RE_0LF0RD_0RA1LE_0LC1LC_1LD0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LE_0RF0LD_0LA1RE_0RC1RC_1RD0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19341_09 : ~halts (TM_from_str "1RB1LA_1LC1RE_0LF1LD_1RA0LG_0LD0RF_0RD1RE_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19341_10 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RC1LD_1RA0LG_0LD0RF_0RD1RE_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19341_11 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LA1LD_1RA0LG_0LD0RF_0RD1RE_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19341_12 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LE0LD_0LC---_0LF0LG_0RA0RF_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LE_1RE0RD_0RC---_0RF0RG_0LA0LF_1LB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19341_13 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LE0LD_0LC---_1LF0LF_1RB0RG_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LE_1RE0RD_0RC---_1RF0RF_1LB0LG_0LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19341_14 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RE1LD_1RA0LG_0LD0RF_0RD1RE_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.
