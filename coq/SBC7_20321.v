(* SBC7_20321.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20321) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20321_00 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RE0RB_0LC0RA_1RB0LE_0RD0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20321_01 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RE0RB_0LC0RA_1RB0LE_0RD1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=011011 d1a=- *)
Lemma sbc7_20321_02 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RF0LD_1LE---_0RA1LF_0LB0RG_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_1LF0RD_1RE---_0LA1RF_0RB0LG_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C E [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=011011 d1a=- *)
Lemma sbc7_20321_03 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RF0LD_1LE---_0RA1LF_0LB0RG_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_1LF0RD_1RE---_0LA1RF_0RB0LG_0LA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C E [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_20321_04 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RF1LD_0LE0RA_0LC1LG_0RA0LB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_1LF1RD_0RE0LA_0RC1RG_0LA0RB_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_20321_05 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RF1LD_0LE0RA_0LC1LG_0RA0LC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_1LF1RD_0RE0LA_0RC1RG_0LA0RC_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_20321_06 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RG0LD_0LE---_1RF1LG_0RC1LG_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_1LG0RD_0RE---_1LF1RG_0LC1RG_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20321_07 : ~halts (TM_from_str "1RB1RF_1LC1LE_0LF1LD_0RB0RG_0RA0LD_1RE0LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_20321_08 : ~halts (TM_from_str "1RB1RF_1LC1LE_0RA0LD_1RE0RD_0LB0RC_1RG---_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [0] [1;0] [0] [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_20321_09 : ~halts (TM_from_str "1RB1RF_1LC1LE_0RA1RD_1RC1LB_0LD0LG_1LD0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_0LA1LD_1LC1RB_0RD0RG_1RD0LA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20321_10 : ~halts (TM_from_str "1RB1RF_1LC1LE_0RA1RD_1RC1LB_0LD0LG_1LD0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_0LA1LD_1LC1RB_0RD0RG_1RD0LA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20321_11 : ~halts (TM_from_str "1RB1RF_1LC1LE_0RA1RD_1RC1LB_0LD1LG_1LD0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_0LA1LD_1LC1RB_0RD1RG_1RD0LA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110101 d1=010101 d1a=- *)
Lemma sbc7_20321_12 : ~halts (TM_from_str "1RB1RF_1LC1LE_1LD1RC_0RB0LB_0LF0LG_0RA0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_1RD1LC_0LB0RB_0RF0RG_0LA0RD_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B D [1] [0] [0;1] [0] [1;1;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] (@nil Sym) [0;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20321_13 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RE0LD_1LB0LG_0LC1RF_0LF0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_1LE0RD_1RB0RG_0RC1LF_0RF0LA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;0] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20321_14 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RE0LD_1LB1LG_0LC1RF_0LF0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_1LE0RD_1RB1RG_0RC1LF_0RF0LA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;0] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
