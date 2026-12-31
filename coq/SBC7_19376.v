(* SBC7_19376.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19376) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=10001 d1=10101 d1a=101 *)
Lemma sbc7_19376_00 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LE1RA_---0RE_1RC0LF_1LC0LG_1LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LD_1RE1LA_---0LE_1LC0RF_1RC0RG_1RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [0] [1] [1] [1] [1;0;0;0;1] [1;0;1;0;1] [1;1;1;0;0] [1;0;1] [1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19376_01 : ~halts (TM_from_str "1RB1LB_1LC0RD_1RA0LD_0LC0RE_0LF0LC_1LG---_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LD_1LA0RD_0RC0LE_0RF0RC_1RG---_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19376_02 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LF1RD_---0LE_0LA1RF_0RG0LC_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_0RF1LD_---0RE_0RA1LF_0LG0RC_1RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_19376_03 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LD0LB_0LE0LA_1RD0RF_1RB0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_1RD0RB_0RE0RA_1LD0LF_1LB0LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_19376_04 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LD0LB_0LE0LA_1RD0RF_1RB0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_1RD0RB_0RE0RA_1LD0LF_1LB0LG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_19376_05 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LD0LC_0LE0LG_1LF0RD_0RF1RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_1RD0RC_0RE0RG_1RF0LD_0LF1LA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C A [1] [0] [0;1;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19376_06 : ~halts (TM_from_str "1RB1LB_1LC0RE_1RB0LD_1LE1LE_1LF1RA_0RA0LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_1LB0RD_1RE1RE_1RF1LA_0LA0RG_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B E [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19376_07 : ~halts (TM_from_str "1RB1LB_1LC0RE_1RB0LD_1RA1LE_1LF0LG_1LC0LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_1LB0RD_1LA1RE_1RF0RG_1RC0RF_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19376_08 : ~halts (TM_from_str "1RB1LB_1LC0RE_1RB0LD_1RA1LE_1LF1RA_0RA0LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_1LB0RD_1LA1RE_1RF1LA_0LA0RG_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B E [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19376_09 : ~halts (TM_from_str "1RB1LB_1LC0RE_1RB0LD_1RC1LE_1LF1RA_0RA0LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_1LB0RD_1LC1RE_1RF1LA_0LA0RG_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B E [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19376_10 : ~halts (TM_from_str "1RB1LB_1LC0RF_0LD0LD_1LE1LF_1RF---_1LG1RA_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_0RD0RD_1RE1RF_1LF---_1RG1LA_1RC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G F [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19376_11 : ~halts (TM_from_str "1RB1LB_1LC0RF_0LD1RD_0RE0LC_1LF0RB_0LA1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_0RD1LD_0LE0RC_1RF0LB_0RA1LG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19376_12 : ~halts (TM_from_str "1RB1LB_1LC0RF_0LD1RD_0RE0LC_1LF0RB_0LA1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_0RD1LD_0LE0RC_1RF0LB_0RA1LG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19376_13 : ~halts (TM_from_str "1RB1LB_1LC0RF_0LE0LD_1LC1LG_1LA0RF_1RE1LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_0RE0RD_1RC1RG_1RA0LF_1LE1RA_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19376_14 : ~halts (TM_from_str "1RB1LB_1LC0RF_0LF0LD_1LE0LC_1LF0LG_1RB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_0RF0RD_1RE0RC_1RF0RG_1LB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.
