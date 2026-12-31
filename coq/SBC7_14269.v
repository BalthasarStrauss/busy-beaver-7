(* SBC7_14269.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14269) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14269_00 : ~halts (TM_from_str "1RB0LF_1LC1RG_---0LD_1LE1RD_1RF0RA_1LC1RA_0RE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14269_01 : ~halts (TM_from_str "1RB0LF_1LC1RG_0LA0RD_0RB0LE_1RD---_0RB1RC_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14269_02 : ~halts (TM_from_str "1RB0LF_1LC1RG_0LA0RD_0RB0LE_1RF---_0RB1RC_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_14269_03 : ~halts (TM_from_str "1RB0LF_1LC1RG_0LA1LD_1LE0LC_1LF0RB_0RE---_0RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LG_0RA1RD_1RE0RC_1RF0LB_0LE---_0LC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14269_04 : ~halts (TM_from_str "1RB0LF_1LC1RG_0LA1RD_0LB0RE_0LF1RA_0RB0RD_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14269_05 : ~halts (TM_from_str "1RB0LF_1LC1RG_0LA1RD_0LB0RE_1LC1RA_0RB0RD_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14269_06 : ~halts (TM_from_str "1RB0LF_1LC1RG_0LA1RD_0LB0RE_1LC1RA_0RE0RD_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14269_07 : ~halts (TM_from_str "1RB0LF_1LC1RG_0LA1RD_0LE0RE_1LC1RA_0RB0RD_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14269_08 : ~halts (TM_from_str "1RB0LF_1LC1RG_0LA1RD_0LE0RE_1LC1RA_0RE0RD_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14269_09 : ~halts (TM_from_str "1RB0LF_1LC1RG_0LD1RD_0RG1RE_1LA0RA_1LA0LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0110 d1a=- *)
Lemma sbc7_14269_10 : ~halts (TM_from_str "1RB0LF_1LC1RG_0LE0LD_1LB1LA_0RF0RB_0RG---_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [1;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14269_11 : ~halts (TM_from_str "1RB0LF_1LC1RG_0LF0RD_---1RE_0RB0RE_1LA0LB_1LC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14269_12 : ~halts (TM_from_str "1RB0LF_1LC1RG_0RA0LD_1LE---_1RF0LF_0LC0RA_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LG_0LA0RD_1RE---_1LF0RF_0RC0LA_0RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14269_13 : ~halts (TM_from_str "1RB0LF_1LC1RG_0RA0LD_1LE---_1RF1LC_0LC0RA_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LG_0LA0RD_1RE---_1LF1RC_0RC0LA_0RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14269_14 : ~halts (TM_from_str "1RB0LF_1LC1RG_0RA0LD_1LE1LA_1LF1LC_0LC---_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LG_0LA0RD_1RE1RA_1RF1RC_0RC---_0RG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
