(* SBC7_13551.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13551) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13551_00 : ~halts (TM_from_str "1RB0LC_1RC---_1RD0LD_0RE0LD_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_13551_01 : ~halts (TM_from_str "1RB0LC_1RC---_1RD0RA_1RE1LE_1LF0LA_1LG1LF_1RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC---_1LD0LA_1LE1RE_1RF0RA_1RG1RF_1LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F G [0] [1] [1;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13551_02 : ~halts (TM_from_str "1RB0LC_1RC0LA_0LD0RE_1LB0LD_0RF---_1LE1RG_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RA_0RD0LE_1RB0RD_0LF---_1RE1LG_1RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13551_03 : ~halts (TM_from_str "1RB0LC_1RC0LA_0LD0RE_1LB0LD_0RF---_1RG---_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RA_0RD0LE_1RB0RD_0LF---_1LG---_1RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13551_04 : ~halts (TM_from_str "1RB0LC_1RC0LA_0LD0RE_1LB0LD_0RF---_1RG0LC_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RA_0RD0LE_1RB0RD_0LF---_1LG0RC_1RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13551_05 : ~halts (TM_from_str "1RB0LC_1RC0LA_0LD0RE_1LB0LD_0RF0LC_1RG---_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RA_0RD0LE_1RB0RD_0LF0RC_1LG---_1RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13551_06 : ~halts (TM_from_str "1RB0LC_1RC0LA_0LD0RE_1LB0LD_0RF0RC_1RG---_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RA_0RD0LE_1RB0RD_0LF0LC_1LG---_1RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13551_07 : ~halts (TM_from_str "1RB0LC_1RC0LA_0LD0RE_1LB0LE_0RF0LD_1RG---_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RA_0RD0LE_1RB0RE_0LF0RD_1LG---_1RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13551_08 : ~halts (TM_from_str "1RB0LC_1RC0LA_0LD0RE_1LB1LC_0RF0LC_1RG---_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RA_0RD0LE_1RB1RC_0LF0RC_1LG---_1RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13551_09 : ~halts (TM_from_str "1RB0LC_1RC0LA_0LD0RE_1LB1LC_0RF0LC_1RG---_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RA_0RD0LE_1RB1RC_0LF0RC_1LG---_1RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13551_10 : ~halts (TM_from_str "1RB0LC_1RC0LA_0LD0RE_1LB1LC_0RG0RF_1LA0RC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RA_0RD0LE_1RB1RC_0LG0LF_1RA0LC_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D C [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13551_11 : ~halts (TM_from_str "1RB0LC_1RC0LA_0LD0RE_1LB1LE_0RF0RA_1RG---_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RA_0RD0LE_1RB1RE_0LF0LA_1LG---_1RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_13551_12 : ~halts (TM_from_str "1RB0LC_1RC0LA_0LD0RE_1LB1LE_0RF0RA_1RG---_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RA_0RD0LE_1RB1RE_0LF0LA_1LG---_1RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B D [0] [1] [1;1;0] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13551_13 : ~halts (TM_from_str "1RB0LC_1RC0LA_0LD0RF_1LB0LE_1RG0LD_0RE---_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RA_0RD0LF_1RB0RE_1LG0RD_0LE---_1RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D C [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13551_14 : ~halts (TM_from_str "1RB0LC_1RC0LA_0LD0RF_1LB1LE_1RG0RA_0RE---_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RA_0RD0LF_1RB1RE_1LG0LA_0LE---_1RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D C [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.
