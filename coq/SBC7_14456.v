(* SBC7_14456.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14456) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1000 d1a=- *)
Lemma sbc7_14456_00 : ~halts (TM_from_str "1RB0LG_1RC1LG_1LD0RE_1LB0LD_1RF---_0RA1LG_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RG_1RD0LE_1RB0RD_1LF---_0LA1RG_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G D [1] [1] [0;1] [1] [1;0;0;1] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1000 d1a=- *)
Lemma sbc7_14456_01 : ~halts (TM_from_str "1RB0LG_1RC1LG_1LD0RE_1LB0LD_1RF---_0RA1RG_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RG_1RD0LE_1RB0RD_1LF---_0LA1LG_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G D [1] [1] [0;1] [1] [1;0;0;1] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100010 d1=000010 d1a=- *)
Lemma sbc7_14456_02 : ~halts (TM_from_str "1RB0LG_1RC1LG_1RD---_1RE0RG_1LF0LF_0LB0RB_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RG_1LD---_1LE0LG_1RF0RF_0RB0LB_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E G [1] [0] [0] [0] [1;0;0;0;1;0] [0;0;0;0;1;0] [0;0;1;1;0;1] (@nil Sym) [1;0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14456_03 : ~halts (TM_from_str "1RB0LG_1RC1LG_1RD1RD_0RE0RF_0LF---_1LA0RC_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14456_04 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RD_0RE1LD_0RC1LF_1LA---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LD_0LE1RD_0LC1RF_1RA---_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14456_05 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RD_1RF1LE_1LA0LD_1LC---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LD_1LF1RE_1RA0RD_1RC---_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A D [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14456_06 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RE_0RE1LD_0RC1LF_1LA---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LE_0LE1RD_0LC1RF_1RA---_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14456_07 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RE_1LA1LE_0RG0LF_0RC---_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LE_1RA1RE_0LG0RF_0LC---_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A D [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14456_08 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RE_1LA1LE_0RG0LF_0RG---_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LE_1RA1RE_0LG0RF_0LG---_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A D [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14456_09 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RE_1LA1LE_0RG1LF_1LA---_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LE_1RA1RE_0LG1RF_1RA---_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A D [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14456_10 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RF_1RB0LE_0RG1LF_0RA0RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_14456_11 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LC1RD_0RB1RE_1RF0LD_0LA---_1LD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_14456_12 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LC1RD_0RB1RE_1RF1RF_0LA---_1LD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14456_13 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0LD_1LE0LE_1LA0RF_1RA---_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0RD_1RE0RE_1RA0LF_1LA---_0RD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14456_14 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RF_1LA0LE_---1LD_0RG1RG_0LA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.
