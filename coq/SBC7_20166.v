(* SBC7_20166.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20166) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20166_00 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LG0RA_1LE0RF_1RB1LE_0LE1LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RF_1RG0LA_1RE0LF_1LB1RE_0RE1RB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20166_01 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LG0RA_1LE0RF_1RB1LE_0LE1LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RF_1RG0LA_1RE0LF_1LB1RE_0RE1RB_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_20166_02 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA0LB_1RE---_0LG0RC_1LC1RG_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_20166_03 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA0LB_1RE---_1LC0RC_1LC1RG_1LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_20166_04 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA0LB_1RE---_1LF0RC_1LC1RG_0RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_20166_05 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA0LB_1RE0RG_1LC0RC_0RD1RF_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_20166_06 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA0LB_1RE1RF_0LD0RC_1LC1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20166_07 : ~halts (TM_from_str "1RB1RD_1LC0LG_0LF0RA_1LE0RG_0RC1LF_1RB---_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_0RF0LA_1RE0LG_0LC1RF_1LB---_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20166_08 : ~halts (TM_from_str "1RB1RD_1LC0LG_0LF0RA_1LE0RG_1RB1LF_1RB---_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_0RF0LA_1RE0LG_1LB1RF_1LB---_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=101011 d1=011011 d1a=- *)
Lemma sbc7_20166_09 : ~halts (TM_from_str "1RB1RD_1LC0LG_0RA1LD_0LE0RF_1LB1LG_0RA1RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_0LA1RD_0RE0LF_1RB1RG_0LA1LE_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C B [0] [1] [1;0;0] [1] [1;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20166_10 : ~halts (TM_from_str "1RB1RD_1LC0LG_1LF1LD_0LE0LC_1LC0RF_0RG---_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1RF1RD_0RE0RC_1RC0LF_0LG---_1RG1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20166_11 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RE0LD_1LB0RF_1LC1LA_1RE0RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LE0RD_1RB0LF_1RC1RA_1LE0LC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20166_12 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RE0RD_0LD1LB_1RD1RF_0RC0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_20166_13 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LD1RD_1RG1LE_0LG1RF_---0RE_0RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_20166_14 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LD1RD_1RG1LE_0LG1RF_---1RE_0RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1;1] 15000%N. Qed.
