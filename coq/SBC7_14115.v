(* SBC7_14115.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14115) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14115_00 : ~halts (TM_from_str "1RB0LF_0LC0RD_0LA1RD_0RE1RF_0LF1RA_0RG0LD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14115_01 : ~halts (TM_from_str "1RB0LF_0LC0RD_0LA1RD_0RE1RF_1LC1RA_0RG0LD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14115_02 : ~halts (TM_from_str "1RB0LF_0LC0RD_0LA1RD_0RE1RF_1LC1RA_0RG0LD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14115_03 : ~halts (TM_from_str "1RB0LF_0LC0RD_0LA1RD_0RE1RG_1LC1RA_0RE0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14115_04 : ~halts (TM_from_str "1RB0LF_0LC0RD_0LA1RD_1LE1LG_0LF0RB_1LG---_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_0RA1LD_1RE1RG_0RF0LB_1RG---_1LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14115_05 : ~halts (TM_from_str "1RB0LF_0LC0RD_0LC1LA_1RE---_1RC0RG_0LE0RA_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_0RC1RA_1LE---_1LC0LG_0RE0LA_1RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14115_06 : ~halts (TM_from_str "1RB0LF_0LC0RD_0LC1LA_1RE---_1RC0RG_0LE0RA_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_0RC1RA_1LE---_1LC0LG_0RE0LA_1RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14115_07 : ~halts (TM_from_str "1RB0LF_0LC0RD_0LC1LA_1RE---_1RC0RG_0LE0RA_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_0RC1RA_1LE---_1LC0LG_0RE0LA_1RF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14115_08 : ~halts (TM_from_str "1RB0LF_0LC0RD_0LC1LA_1RE---_1RC0RG_0LE0RA_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_0RC1RA_1LE---_1LC0LG_0RE0LA_1RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14115_09 : ~halts (TM_from_str "1RB0LF_0LC0RD_0RE1RD_0RE---_0LF1RA_1RG0LC_1LG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14115_10 : ~halts (TM_from_str "1RB0LF_0LC0RD_0RG1LA_1RE0LF_1RA0RC_1LA1RF_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14115_11 : ~halts (TM_from_str "1RB0LF_0LC0RD_0RG1LD_1RE0LA_1LD1RA_0RD1RC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14115_12 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA0LB_0RE0RE_1LB0RB_1LG---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA0RB_0LE0LE_1RB0LB_1RG---_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14115_13 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA0LB_0RE0RG_1LB0RB_1LG---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA0RB_0LE0LG_1RB0LB_1RG---_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_14115_14 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA0LC_0RE---_1LB0RB_1LG1LD_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA0RC_0LE---_1RB0LB_1RG1RD_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C F [0] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.
