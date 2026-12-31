(* SBC7_13833.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13833) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13833_00 : ~halts (TM_from_str "1RB0LE_0LC1LG_1RF0LD_0LE0RD_1RC1LB_1LA1LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RG_1LF0RD_0RE0LD_1LC1RB_1RA1RD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13833_01 : ~halts (TM_from_str "1RB0LE_0LC1LG_1RF0LD_0LE0RD_1RC1LB_1LA1LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RG_1LF0RD_0RE0LD_1LC1RB_1RA1RD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13833_02 : ~halts (TM_from_str "1RB0LE_0LC1LG_1RF0LD_0LE0RD_1RC1LB_1LA1LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RG_1LF0RD_0RE0LD_1LC1RB_1RA1RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13833_03 : ~halts (TM_from_str "1RB0LE_0LC1LG_1RF0LD_0LE0RD_1RC1LB_1LA1LD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RG_1LF0RD_0RE0LD_1LC1RB_1RA1RD_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13833_04 : ~halts (TM_from_str "1RB0LE_0LC1LG_1RF0LD_0LE0RD_1RC1LB_1LA1LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RG_1LF0RD_0RE0LD_1LC1RB_1RA1RD_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13833_05 : ~halts (TM_from_str "1RB0LE_0LC1LG_1RF0LD_0LE0RE_1RC1LB_1LA0LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RG_1LF0RD_0RE0LE_1LC1RB_1RA0RD_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13833_06 : ~halts (TM_from_str "1RB0LE_0LC1RA_0RD1LB_0LE0RF_1RF0LF_0RG---_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13833_07 : ~halts (TM_from_str "1RB0LE_0LC1RA_0RD1LB_0LE0RF_1RF1RB_0RG---_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13833_08 : ~halts (TM_from_str "1RB0LE_0LC1RA_0RD1RD_0LE0RF_1RF1LB_0RG---_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_13833_09 : ~halts (TM_from_str "1RB0LE_0LC1RA_0RE0RD_1RC1RG_1LF0RA_1LA1LC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13833_10 : ~halts (TM_from_str "1RB0LE_0LC1RA_1LE0RD_1RE---_0RB1LF_0LG0LD_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LA_1RE0LD_1LE---_0LB1RF_0RG0RD_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13833_11 : ~halts (TM_from_str "1RB0LE_0LC1RA_1LE0RD_1RE---_0RB1LF_0LG0LD_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LA_1RE0LD_1LE---_0LB1RF_0RG0RD_1LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13833_12 : ~halts (TM_from_str "1RB0LE_0LC1RA_1LE0RD_1RE1RF_1LD1LG_---0RB_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LA_1RE0LD_1LE1LF_1RD1RG_---0LB_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E G [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13833_13 : ~halts (TM_from_str "1RB0LE_0LC1RA_1RE1LD_1LB0RF_0RD0LG_0LC1LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LA_1LE1RD_1RB0LF_0LD0RG_0RC1RE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13833_14 : ~halts (TM_from_str "1RB0LE_0LC1RA_1RE1LD_1LB1LF_0RD0LB_0RG---_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LA_1LE1RD_1RB1RF_0LD0RB_0LG---_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
