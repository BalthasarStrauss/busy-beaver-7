(* SBC7_19966.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19966) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19966_00 : ~halts (TM_from_str "1RB1LG_1LC0LD_1LA0LC_1RE0RD_0RF0RA_1RB0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RD_1RA0RC_1LE0LD_0LF0LA_1LB0RF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A C [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19966_01 : ~halts (TM_from_str "1RB1LG_1LC0LD_1LA0LC_1RE0RD_0RF0RF_1RB0LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RD_1RA0RC_1LE0LD_0LF0LF_1LB0RA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A C [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_19966_02 : ~halts (TM_from_str "1RB1LG_1LC0LD_1LE1LA_0LA0RC_0RF---_---1RA_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RD_1RE1RA_0RA0LC_0LF---_---1LA_0RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B B A [1] [0] [1;0] [0] [1;0;0;0] [1;1;1;0] [1;0;1;0] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_19966_03 : ~halts (TM_from_str "1RB1LG_1LC0LD_1LF1LA_0LA0RE_1LF1RA_0RE---_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RD_1RF1RA_0RA0LE_1RF1LA_0LE---_0RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A G D [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19966_04 : ~halts (TM_from_str "1RB1LG_1LC0LD_1LF1LA_0LB1RE_1LB0RF_1RC0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RD_1RF1RA_0RB1LE_1RB0LF_1LC0LD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19966_05 : ~halts (TM_from_str "1RB1LG_1LC0LD_1RD0LB_0LA0RE_1RF0LC_0RD0RF_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19966_06 : ~halts (TM_from_str "1RB1LG_1LC0LD_1RD0LB_0LA0RE_1RF1RC_0RD0RF_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19966_07 : ~halts (TM_from_str "1RB1LG_1LC0LD_1RD0LB_0LA0RE_1RF1RD_0RD0RF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19966_08 : ~halts (TM_from_str "1RB1LG_1LC0LD_1RE0LD_1LA0RE_0RF0RA_1LC0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RD_1LE0RD_1RA0LE_0LF0LA_1RC0LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F G D [0] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19966_09 : ~halts (TM_from_str "1RB1LG_1LC0LD_1RE0RB_1LA0RC_0RF0LA_1RA---_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RD_1LE0LB_1RA0LC_0LF0RA_1LA---_0RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A G [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_19966_10 : ~halts (TM_from_str "1RB1LG_1LC0LD_1RF0LD_0LE0RD_0RC1LG_0RA1RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RD_1LF0RD_0RE0LD_0LC1RG_0LA1LF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [0] [1;0;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19966_11 : ~halts (TM_from_str "1RB1LG_1LC0LE_0LD0LC_1LA1RD_1RF0RE_0RA0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RE_0RD0RC_1RA1LD_1LF0LE_0LA0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F G C [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19966_12 : ~halts (TM_from_str "1RB1LG_1LC0LE_0LF1RD_1RF1LB_1LA0RD_0RA0RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RE_0RF1LD_1LF1RB_1RA0LD_0LA0LC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A C [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19966_13 : ~halts (TM_from_str "1RB1LG_1LC0LE_1RD0LB_0RF0RA_1LC1RD_1RA0LB_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19966_14 : ~halts (TM_from_str "1RB1LG_1LC0LE_1RD0LB_0RF0RA_1LC1RD_1RA0LE_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.
