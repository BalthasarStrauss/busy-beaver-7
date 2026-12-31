(* SBC7_13779.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13779) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13779_00 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD0RF_0LE0RA_1RF0RC_0LF1LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD0LF_0RE0LA_1LF0LC_0RF1RA_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E D [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13779_01 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1LA_1LE0RA_1LA0LF_0RD---_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1RA_1RE0LA_1RA0RF_0LD---_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_13779_02 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1LA_1RF1LE_0RG0LC_0LE1LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1RA_1LF1RE_0LG0RC_0RE1RC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_13779_03 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RA_0LF1LE_0LB0LF_1LA1LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1LA_0RF1RE_0RB0RF_1RA1RD_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_13779_04 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RA_1RD1LE_0LB0LF_1LA1LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1LA_1LD1RE_0RB0RF_1RA1RD_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_13779_05 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RB_0LE0RA_1RF0RC_0LF1LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1LB_0RE0LA_1LF0LC_0RF1RA_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_13779_06 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RF_0RG1RE_1LA1LF_0RB0LE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_13779_07 : ~halts (TM_from_str "1RB0LD_1RC0RG_1RD0RB_0LA1RE_1LA1RF_0RA0RC_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E C [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_13779_08 : ~halts (TM_from_str "1RB0LD_1RC0RG_1RD0RC_1LE1RF_1RC1LA_0RA0RB_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13779_09 : ~halts (TM_from_str "1RB0LD_1RC0RG_1RD0RC_1LE1RF_1RC1LA_0RA0RE_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13779_10 : ~halts (TM_from_str "1RB0LD_1RC0RG_1RD1LE_1LC---_1LF0RA_1RG0RC_1LF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13779_11 : ~halts (TM_from_str "1RB0LD_1RC1LA_0LA0RE_0LA1LB_0RF1LC_0RG---_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RA_0RA0LE_0RA1RB_0LF1RC_0LG---_1RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D A [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13779_12 : ~halts (TM_from_str "1RB0LD_1RC1LA_0LA0RE_0LA1LB_0RF1LD_0RG---_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RA_0RA0LE_0RA1RB_0LF1RD_0LG---_1RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D A [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13779_13 : ~halts (TM_from_str "1RB0LD_1RC1LA_0LB---_0RE0LC_1LF0RF_0LG0RF_1RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RA_0RB---_0LE0RC_1RF0LF_0RG0LF_1LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13779_14 : ~halts (TM_from_str "1RB0LD_1RC1LA_0LB---_0RE0LC_1LF0RF_0LG0RF_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RA_0RB---_0LE0RC_1RF0LF_0RG0LF_1LD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
