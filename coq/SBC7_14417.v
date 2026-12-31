(* SBC7_14417.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14417) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14417_00 : ~halts (TM_from_str "1RB0LG_1LC1LF_1RE0LD_0RB1LE_0LA1RB_0LD0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RF_1LE0RD_0LB1RE_0RA1LB_0RD0LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14417_01 : ~halts (TM_from_str "1RB0LG_1LC1LF_1RG1RD_0LG1LE_0RA0LF_1LD---_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RF_1LG1LD_0RG1RE_0LA0RF_1RD---_1RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14417_02 : ~halts (TM_from_str "1RB0LG_1LC1LG_---0RD_0LA1LE_0LF---_1RA1LD_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RG_---0LD_0RA1RE_0RF---_1LA1RD_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14417_03 : ~halts (TM_from_str "1RB0LG_1LC1LG_0LD1LD_0LE0LC_0LF0RF_1RG---_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RG_0RD1RD_0RE0RC_0RF0LF_1LG---_1LD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14417_04 : ~halts (TM_from_str "1RB0LG_1LC1LG_0LF0RD_0LA0LE_0RB---_1RA1LD_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RG_0RF0LD_0RA0RE_0LB---_1LA1RD_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14417_05 : ~halts (TM_from_str "1RB0LG_1LC1LG_0RA0LD_0LE---_1LF0RC_1RE0LB_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RG_0LA0RD_0RE---_1RF0LC_1LE0RB_0RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14417_06 : ~halts (TM_from_str "1RB0LG_1LC1LG_1RB0RD_0LA1LE_0LF---_1RC1LD_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RG_1LB0LD_0RA1RE_0RF---_1LC1RD_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14417_07 : ~halts (TM_from_str "1RB0LG_1LC1RA_1LD1RC_1LA1LE_1LF0LF_1LB1LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_1RD1LC_1RA1RE_1RF0RF_1RB1RE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=100001 d1=100101 d1a=- *)
Lemma sbc7_14417_08 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RA0LD_1LE1LG_0LF---_1RC0LB_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [1;0;0;0;0;1] [1;0;0;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14417_09 : ~halts (TM_from_str "1RB0LG_1LC1RB_0LE0LD_1LA0RC_1RF1LF_0RB---_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LB_0RE0RD_1RA0LC_1LF1RF_0LB---_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14417_10 : ~halts (TM_from_str "1RB0LG_1LC1RB_0LE0LD_1LA0RC_1RF1LF_0RB---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LB_0RE0RD_1RA0LC_1LF1RF_0LB---_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_14417_11 : ~halts (TM_from_str "1RB0LG_1LC1RC_---1LD_1RE1LF_---0RF_0LA1RA_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LC_---1RD_1LE1RF_---0LF_0RA1LA_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_14417_12 : ~halts (TM_from_str "1RB0LG_1LC1RC_---1LD_1RE1LF_0RC0RF_0LA1RA_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LC_---1RD_1LE1RF_0LC0LF_0RA1LA_1RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14417_13 : ~halts (TM_from_str "1RB0LG_1LC1RC_0LG1LD_0RE0LB_0RA0LF_1LA---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LC_0RG1RD_0LE0RB_0LA0RF_1RA---_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14417_14 : ~halts (TM_from_str "1RB0LG_1LC1RC_0LG1LD_0RE0LB_0RA0LF_1LA---_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LC_0RG1RD_0LE0RB_0LA0RF_1RA---_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
