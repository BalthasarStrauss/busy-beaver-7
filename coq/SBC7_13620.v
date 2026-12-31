(* SBC7_13620.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13620) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13620_00 : ~halts (TM_from_str "1RB0LD_0LC0RF_0LA1RD_0RE0LF_1LC1RA_0RE0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13620_01 : ~halts (TM_from_str "1RB0LD_0LC0RF_0LA1RD_0RE0LF_1LC1RA_0RE0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13620_02 : ~halts (TM_from_str "1RB0LD_0LC0RF_0LA1RD_0RE0LF_1LC1RA_0RE1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13620_03 : ~halts (TM_from_str "1RB0LD_0LC0RF_0LA1RD_0RE0LG_1LC1RA_0RE---_0RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13620_04 : ~halts (TM_from_str "1RB0LD_0LC0RF_0LA1RD_0RE0LG_1LC1RA_0RE---_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13620_05 : ~halts (TM_from_str "1RB0LD_0LC0RF_0LA1RD_0RE0LG_1LC1RA_0RE---_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13620_06 : ~halts (TM_from_str "1RB0LD_0LC0RF_0LA1RD_0RE0LG_1LC1RA_0RE---_0RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13620_07 : ~halts (TM_from_str "1RB0LD_0LC0RF_0LE1RD_0RE0RC_1LF1RA_0LA1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13620_08 : ~halts (TM_from_str "1RB0LD_0LC0RF_0LG1RD_1LE0LG_1LA1LE_---1RC_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LF_0RG1LD_1RE0RG_1RA1RE_---1LC_0LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13620_09 : ~halts (TM_from_str "1RB0LD_0LC0RF_0RA1RD_0RE0LG_1LF1RA_0LA---_0RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13620_10 : ~halts (TM_from_str "1RB0LD_0LC0RF_1LA0LD_1LE1RE_1LB0LG_1RC0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LF_1RA0RD_1RE1LE_1RB0RG_1LC0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13620_11 : ~halts (TM_from_str "1RB0LD_0LC0RF_1LA1RC_1LE---_1LB0LG_0RG1LB_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LF_1RA1LC_1RE---_1RB0RG_0LG1RB_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G G D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13620_12 : ~halts (TM_from_str "1RB0LD_0LC0RF_1LA1RC_1LE---_1LB1LG_0RG1LB_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LF_1RA1LC_1RE---_1RB1RG_0LG1RB_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D G [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13620_13 : ~halts (TM_from_str "1RB0LD_0LC0RF_1LA1RC_1LE0RA_1LA0LG_1RB0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LF_1RA1LC_1RE0LA_1RA0RG_1LB0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13620_14 : ~halts (TM_from_str "1RB0LD_0LC0RF_1LC1RD_1LE0LG_1LA1LE_---1RC_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LF_1RC1LD_1RE0RG_1RA1RE_---1LC_0LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
