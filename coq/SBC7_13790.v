(* SBC7_13790.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13790) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13790_00 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RE_1LF1LA_0RB1RG_0RD1RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B E [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13790_01 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RF_0LE1RD_0RA1LA_0RB0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13790_02 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RF_0LE1RD_0RA1LA_0RB0RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13790_03 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RF_0LE1RD_0RA1LA_0RB1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13790_04 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD1LE_0LG0LC_0RF0LF_1LC0RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD1RE_0RG0RC_0LF0RF_1RC0LA_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13790_05 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD1LE_1LG0LC_0RF0LF_1LC0RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD1RE_1RG0RC_0LF0RF_1RC0LA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_13790_06 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD1RF_0RE1RD_1LF1RC_0LG---_1RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13790_07 : ~halts (TM_from_str "1RB0LD_1RC1RC_0RD0RA_1LE0LF_1RD0RC_1RG1LF_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13790_08 : ~halts (TM_from_str "1RB0LD_1RC1RC_1LA---_1LF1RE_0RA0RF_1RG0LB_1RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13790_09 : ~halts (TM_from_str "1RB0LD_1RC1RC_1LA0RF_0LE1RC_1RA0LC_1RG0RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13790_10 : ~halts (TM_from_str "1RB0LD_1RC1RC_1LA0RF_0LE1RC_1RA0LC_1RG0RB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13790_11 : ~halts (TM_from_str "1RB0LD_1RC1RC_1LD1RF_0RE1RD_1LF1RC_0LG---_1RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=- *)
Lemma sbc7_13790_12 : ~halts (TM_from_str "1RB0LD_1RC1RD_0LB---_1LE0RA_1RF1LA_0RE0LG_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E F [0] [0] [0] [0] [1;0] [1;1] [0;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13790_13 : ~halts (TM_from_str "1RB0LD_1RC1RD_0LB1LD_1LE0LF_1LA0RC_1LG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LD_0RB1RD_1RE0RF_1RA0LC_1RG0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13790_14 : ~halts (TM_from_str "1RB0LD_1RC1RD_0RD---_1LE1RF_0LB0RA_0RG1RE_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
