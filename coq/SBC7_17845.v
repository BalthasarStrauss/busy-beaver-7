(* SBC7_17845.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17845) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17845_00 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RB_0LE0LE_1LA1LC_1LG0LD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD0LB_0RE0RE_1RA1RC_1RG0RD_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=100101 d1=001101 d1a=001 *)
Lemma sbc7_17845_01 : ~halts (TM_from_str "1RB0LG_0LC---_1RF1LD_0LE0LA_1LF0RC_1LG1RE_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_1LF1RD_0RE0RA_1RF0LC_1RG1LE_1RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D A [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17845_02 : ~halts (TM_from_str "1RB0LG_0LC0RB_1RA1RD_0RE---_1LF0RB_0LA0LF_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LB_1LA1LD_0LE---_1RF0LB_0RA0RF_1RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17845_03 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LC_1RE1LE_0RF---_1LB1LA_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA0RC_1LE1RE_0LF---_1RB1RA_1LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C G [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_17845_04 : ~halts (TM_from_str "1RB0LG_0LC0RF_0RE1LD_0LE---_1LA0RA_1RE0RA_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_0LE1RD_0RE---_1RA0LA_1LE0LA_1RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17845_05 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RE0RD_1LB1RB_1LE1LA_---1RC_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_1LE0LD_1RB1LB_1RE1RA_---1LC_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_17845_06 : ~halts (TM_from_str "1RB0LG_0RC---_0LD1RF_1LE0LG_0LA1LE_0LG1RD_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0RD1LF_1RE0RG_0RA1RE_0RG1LD_1RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_17845_07 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RF_0LE0RA_1RB1LC_0RG0LD_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LF_0RE0LA_1LB1RC_0LG0RD_0RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17845_08 : ~halts (TM_from_str "1RB0LG_0RC0LA_1RD0LA_1RE---_1LF0RC_1LB0LF_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_1LD0RA_1LE---_1RF0LC_1RB0RF_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17845_09 : ~halts (TM_from_str "1RB0LG_0RC0LF_0RD---_1LE0RE_0LF1LC_1LA1RB_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_0LD---_1RE0LE_0RF1RC_1RA1LB_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17845_10 : ~halts (TM_from_str "1RB0LG_0RC0RE_1RD---_1LE1RB_0LF0LE_1RB1LA_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LE_1LD---_1RE1LB_0RF0RE_1LB1RA_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17845_11 : ~halts (TM_from_str "1RB0LG_0RC1LC_1LD1RF_1LE1LA_1LB0LD_1LF0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RC_1RD1LF_1RE1RA_1RB0RD_1RF0LA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17845_12 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LD0RF_0LE0LA_1LF0LE_1RB1RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RD_1RD0LF_0RE0RA_1RF0RE_1LB1LB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [0] [0] [1;0;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17845_13 : ~halts (TM_from_str "1RB0LG_0RC1LE_1RD0LA_1LE0RC_0RA0LF_1LB0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_1LD0RA_1RE0LC_0LA0RF_1RB0RA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_17845_14 : ~halts (TM_from_str "1RB0LG_0RC1LE_1RD0RE_1LB---_0LF0LA_0RF1LA_1LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_1LD0LE_1RB---_0RF0RA_0LF1RA_1RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.
