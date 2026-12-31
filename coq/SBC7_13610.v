(* SBC7_13610.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13610) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13610_00 : ~halts (TM_from_str "1RB0LD_0LC0RD_0RF1RD_0RE1RF_1LF1RG_0LA---_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13610_01 : ~halts (TM_from_str "1RB0LD_0LC0RD_0RF1RD_1LE1RC_0LC0RA_1LA0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13610_02 : ~halts (TM_from_str "1RB0LD_0LC0RD_0RG1LA_1RE0RF_1RA0RC_1LB---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13610_03 : ~halts (TM_from_str "1RB0LD_0LC0RD_0RG1RD_0RE0LC_1LF1RA_0LA---_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13610_04 : ~halts (TM_from_str "1RB0LD_0LC0RD_1LA0LC_1RE0LB_1RF---_1LC0RG_1RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1RA0RC_1LE0RB_1LF---_1RC0LG_1LE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13610_05 : ~halts (TM_from_str "1RB0LD_0LC0RD_1LA0RB_1RE0RF_1RA0RG_1LB---_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13610_06 : ~halts (TM_from_str "1RB0LD_0LC0RD_1LA1LA_1RE0RF_1RA0RG_1LB---_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13610_07 : ~halts (TM_from_str "1RB0LD_0LC0RD_1LE1RD_0RE0LD_1LF1RG_0LA---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13610_08 : ~halts (TM_from_str "1RB0LD_0LC0RD_1LE1RD_0RE1LF_1LF1RG_0LA---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13610_09 : ~halts (TM_from_str "1RB0LD_0LC0RD_1LE1RD_0RE1LF_1LF1RG_0LA---_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_13610_10 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RB1LA_0LE0RC_1RF1LG_1LF1LE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1LB1RA_0RE0LC_1LF1RG_1RF1RE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13610_11 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RB1LA_0LE0RF_1RF0LG_1LB1RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1LB1RA_0RE0LF_1LF0RG_1RB1LB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13610_12 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RB1LA_1RE0RF_1RA0RG_1LB---_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13610_13 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RB1LA_1RE0RF_1RA0RG_1LB---_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13610_14 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RB1RD_0RE0LB_1LF1RG_0LA---_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
