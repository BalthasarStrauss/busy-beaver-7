(* SBC7_13526.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13526) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13526_00 : ~halts (TM_from_str "1RB0LC_1LC0RD_1RA1RD_0RE0LD_1LF1RG_1LC---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13526_01 : ~halts (TM_from_str "1RB0LC_1LC0RD_1RA1RD_0RE0LD_1LF1RG_1LC---_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13526_02 : ~halts (TM_from_str "1RB0LC_1LC0RD_1RA1RD_0RG1RE_0LF---_0RB0LD_1LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=011 d1a=01 *)
Lemma sbc7_13526_03 : ~halts (TM_from_str "1RB0LC_1LC0RD_1RD0LC_0LE1RA_0RF1LA_1RG---_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G F [0] [1] [0] [1] [0;0;1] [0;1;1] [0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13526_04 : ~halts (TM_from_str "1RB0LC_1LC0RD_1RF0RD_0RE1LE_1LF0RA_0RG0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_13526_05 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LE0LD_1LB0LF_0RA1RA_0LE0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_0RE0RD_1RB0RF_0LA1LA_0RE0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C E [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13526_06 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LE0RD_0LG0RB_0LF0RE_1RA1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_0RE0LD_0RG0LB_0RF0LE_1LA1RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E G [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13526_07 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LE0RD_0LG0RB_0LF1LG_1RA1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_0RE0LD_0RG0LB_0RF1RG_1LA1RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F A [1] [0] [1;0;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13526_08 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LE0RD_0LG0RB_0LF1RA_1RA1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_0RE0LD_0RG0LB_0RF1LA_1LA1RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F A [1] [0] [1;0;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13526_09 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LE1LD_1LC1LE_1RF1LG_0RD0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_0RE1RD_1RC1RE_1LF1RG_0LD0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13526_10 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LF1RD_---1RE_0LF1LG_1RG1LB_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_0RF1LD_---1LE_0RF1RG_1LG1RB_0LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13526_11 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LG1LD_0RE---_0LG1RF_0RB0LA_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_0RG1RD_0LE---_0RG1LF_0LB0RA_1LF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_13526_12 : ~halts (TM_from_str "1RB0LC_1LC0RE_0RD1LC_0RA0LE_0LF0RD_0LG---_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [1] [1] [1;1;0] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13526_13 : ~halts (TM_from_str "1RB0LC_1LC0RE_0RF1LD_1LA---_1RB1RF_0LB1LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_0LF1RD_1RA---_1LB1LF_0RB1RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13526_14 : ~halts (TM_from_str "1RB0LC_1LC0RE_0RF1LD_1LA---_1RB1RF_0LB1LG_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_0LF1RD_1RA---_1LB1LF_0RB1RG_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
