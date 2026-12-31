(* SBC7_14056.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14056) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14056_00 : ~halts (TM_from_str "1RB0LE_1LC1RG_0LE0RD_1RF1LC_0LD1RF_0RA0RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A D [0] [0] [0;1;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14056_01 : ~halts (TM_from_str "1RB0LE_1LC1RG_0LF0RD_0RB0LE_0RB---_1RE0LA_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_14056_02 : ~halts (TM_from_str "1RB0LE_1LC1RG_0LG0LD_1RE1RA_0LE1RF_0RB---_1RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_14056_03 : ~halts (TM_from_str "1RB0LE_1LC1RG_0LG0LD_1RE1RA_1LD1RF_0RB---_1RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14056_04 : ~halts (TM_from_str "1RB0LE_1LC1RG_0RA0RD_1LG1RE_1LF0RF_0LC1LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F G [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_14056_05 : ~halts (TM_from_str "1RB0LE_1LC1RG_0RA0RD_1RD1RE_1LF0RA_1LD1LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14056_06 : ~halts (TM_from_str "1RB0LE_1LC1RG_0RE0LD_1LB1RG_0RG0LF_0LE---_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14056_07 : ~halts (TM_from_str "1RB0LE_1LC1RG_0RG1RD_---0LA_0LF0LC_1RG1LB_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LG_0LG1LD_---0RA_0RF0RC_1LG1RB_0LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14056_08 : ~halts (TM_from_str "1RB0LE_1LC1RG_1LA0RD_0LC1RE_1LF0RA_0LD0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LG_1RA0LD_0RC1LE_1RF0LA_0RD0RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D E [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14056_09 : ~halts (TM_from_str "1RB0LE_1LC1RG_1LD0LC_1LE1LF_0RD---_0LG0LB_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LG_1RD0RC_1RE1RF_0LD---_0RG0RB_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_14056_10 : ~halts (TM_from_str "1RB0LE_1LC1RG_1LD1LC_0LE0LB_0LF0RF_1RD---_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LG_1RD1RC_0RE0RB_0RF0LF_1LD---_1LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_14056_11 : ~halts (TM_from_str "1RB0LE_1LC1RG_1LD1LC_0LE0LB_0LF0RF_1RD---_1RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LG_1RD1RC_0RE0RB_0RF0LF_1LD---_1LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_14056_12 : ~halts (TM_from_str "1RB0LE_1LC1RG_1LD1LC_0LE0LB_1RF0RE_0LE1RA_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LG_1RD1RC_0RE0RB_1LF0LE_0RE1LA_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_14056_13 : ~halts (TM_from_str "1RB0LE_1LC1RG_1LD1LC_0LE0LB_1RF0RE_1LF1RA_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LG_1RD1RC_0RE0RB_1LF0LE_1RF1LA_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14056_14 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RA1LD_0RD0LB_---1RF_1RF0RC_0RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
