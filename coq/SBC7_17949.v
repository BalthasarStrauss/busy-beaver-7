(* SBC7_17949.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17949) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_17949_00 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1RF_0LE0LG_1RB1LC_0RA0LB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD1LF_0RE0RG_1LB1RC_0LA0RB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B G [1] [0] [0;1] [0] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;1;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17949_01 : ~halts (TM_from_str "1RB0LC_0RC0RC_0LD1RE_1RE1LF_0RF0LA_1LC1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LC_0RD1LE_1LE1RF_0LF0RA_1RC1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17949_02 : ~halts (TM_from_str "1RB0LC_0RC0RC_1LD1RE_1LA0LD_0LE0RF_1RG---_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LC_1RD1LE_1RA0RD_0RE0LF_1LG---_1RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F D A [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17949_03 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA0RF_1RE0LB_1LA1RG_1LD---_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=11 *)
Lemma sbc7_17949_04 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD---_1LE1RG_1LF0LE_1RB0LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LD_1RD---_1RE1LG_1RF0RE_1LB0RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_17949_05 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD0RA_1LE0RG_1LA0LF_0LE---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LD_1RD0LA_1RE0LG_1RA0RF_0RE---_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_17949_06 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD0RG_1LE0RG_1LA0LF_0LE---_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LD_1RD0LG_1RE0LG_1RA0RF_0RE---_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_17949_07 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD0RG_1LE0RG_1LA0LF_0LE---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LD_1RD0LG_1RE0LG_1RA0RF_0RE---_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_17949_08 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LB0LD_1LA0RA_1LF0RF_1RE1RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17949_09 : ~halts (TM_from_str "1RB0LC_0RC0RF_0LD---_0LE0RA_0RG1LF_1LD0RG_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LF_0RD---_0RE0LA_0LG1RF_1RD0LG_1RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_17949_10 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RG_1LE---_1LA0LD_---0RC_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LF_1RD0LG_1RE---_1RA0RD_---0LC_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_17949_11 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RG_1LE---_1LA0LD_---0RC_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LF_1RD0LG_1RE---_1RA0RD_---0LC_1LB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_17949_12 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RG_1LE---_1LA0LD_1RB0RC_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LF_1RD0LG_1RE---_1RA0RD_1LB0LC_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_17949_13 : ~halts (TM_from_str "1RB0LC_0RC1LA_1LD0RF_0LE1LF_1RB1LC_0LE0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RA_1RD0LF_0RE1RF_1LB1RC_0RE0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_17949_14 : ~halts (TM_from_str "1RB0LC_0RC1LA_1LD0RF_0LE1LF_1RB1LC_0LE0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RA_1RD0LF_0RE1RF_1LB1RC_0RE0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
