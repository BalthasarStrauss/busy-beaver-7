(* SBC7_19766.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19766) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19766_00 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RE1LD_0RE---_0LB0LF_1LG0LC_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1LE1RD_0LE---_0RB0RF_1RG0RC_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19766_01 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RG0LD_1LE---_1LF0LF_0LC0RG_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1LG0RD_1RE---_1RF0RF_0RC0LG_0RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19766_02 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RG0LD_1LE1RC_1LF0LF_0LC0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1LG0RD_1RE1LC_1RF0RF_0RC0LD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_19766_03 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RG1LD_0LE0LE_0RE1LF_0LG---_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1LG1RD_0RE0RE_0LE1RF_0RG---_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C C B [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_19766_04 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RG1LD_0LE0RA_0RE1LF_0LG---_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1LG1RD_0RE0LA_0LE1RF_0RG---_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C C B [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_19766_05 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RG1LD_0LE0RE_0RE1LF_0LG---_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1LG1RD_0RE0LE_0LE1RF_0RG---_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C C B [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19766_06 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LE1RD_1RF0RB_0RG1LF_0LA---_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LB_0RE1LD_1LF0LB_0LG1RF_0RA---_1LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19766_07 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LG1RD_1LA0LC_0LF---_0RD0LC_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LB_0RG1LD_1RA0RC_0RF---_0LD0RC_0LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19766_08 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LG1RD_1LA1RE_0LF---_0RD0LC_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LB_0RG1LD_1RA1LE_0RF---_0LD0RC_0LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19766_09 : ~halts (TM_from_str "1RB1LE_1LC0RB_1RA1LD_0LC0LF_---0LC_1LG0LE_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LB_1LA1RD_0RC0RF_---0RC_1RG0RE_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19766_10 : ~halts (TM_from_str "1RB1LE_1LC0RB_1RA1LD_0LC0LF_---0LC_1LG0LE_1LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LB_1LA1RD_0RC0RF_---0RC_1RG0RE_1RB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19766_11 : ~halts (TM_from_str "1RB1LE_1LC0RB_1RA1LD_0RB0LF_---0LC_1LG0LE_1LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LB_1LA1RD_0LB0RF_---0RC_1RG0RE_1RB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19766_12 : ~halts (TM_from_str "1RB1LE_1LC0RB_1RA1LD_0RB0LF_---0LC_1LG0LE_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LB_1LA1RD_0LB0RF_---0RC_1RG0RE_1RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19766_13 : ~halts (TM_from_str "1RB1LE_1LC0RB_1RA1LD_0RE0LF_---0LC_1LG0LE_1LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LB_1LA1RD_0LE0RF_---0RC_1RG0RE_1RB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19766_14 : ~halts (TM_from_str "1RB1LE_1LC0RB_1RA1LD_1LA0LF_---0LC_1LG0LE_1LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LB_1LA1RD_1RA0RF_---0RC_1RG0RE_1RB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.
