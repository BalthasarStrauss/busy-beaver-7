(* SBC7_16378.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16378) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16378_00 : ~halts (TM_from_str "1RB1LF_0RC0LD_1LC1LD_0LE1RA_1LA0RA_---0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RD_1RC1RD_0RE1LA_1RA0LA_---0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_16378_01 : ~halts (TM_from_str "1RB1LF_0RC0LD_1LD1LA_1LE0RE_1RG1RC_0LB1RB_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RD_1RD1RA_1RE0LE_1LG1LC_0RB1LB_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16378_02 : ~halts (TM_from_str "1RB1LF_0RC0LD_1LD1LE_0LE0RA_1RB1LF_0LB1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RD_1RD1RE_0RE0LA_1LB1RF_0RB1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_16378_03 : ~halts (TM_from_str "1RB1LF_0RC0LD_1LD1RA_1LE0LC_0LA0LA_1LG0LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RD_1RD1LA_1RE0RC_0RA0RA_1RG0RA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C E G [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16378_04 : ~halts (TM_from_str "1RB1LF_0RC0LE_0LD1RG_0RE1RD_1LF---_0LA0RB_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_16378_05 : ~halts (TM_from_str "1RB1LF_0RC0LE_0RD---_1RE1RG_0LA0RA_0LE0RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B G [1] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_16378_06 : ~halts (TM_from_str "1RB1LF_0RC0LE_0RD0LC_1LE0RG_0LF---_0LA0LB_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_0LD0RC_1RE0LG_0RF---_0RA0RB_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F A [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16378_07 : ~halts (TM_from_str "1RB1LF_0RC0LE_0RD0LE_1RE0RC_1LA1RB_0RF0LG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_16378_08 : ~halts (TM_from_str "1RB1LF_0RC0LE_0RD1LE_1LE0RG_0LF---_0LA0LB_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_0LD1RE_1RE0LG_0RF---_0RA0RB_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A B [0] [0] [1;0;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_16378_09 : ~halts (TM_from_str "1RB1LF_0RC0LE_0RD1LE_1LE0RG_0LF---_0LA0LB_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_0LD1RE_1RE0LG_0RF---_0RA0RB_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A B [0] [0] [1;0;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_16378_10 : ~halts (TM_from_str "1RB1LF_0RC0LE_0RD1LG_1LE0RF_0LF0LB_0LA1LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_0LD1RG_1RE0LF_0RF0RB_0RA1RC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A B [0] [0] [1;0;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_16378_11 : ~halts (TM_from_str "1RB1LF_0RC0LE_1LD0LA_0RD1RE_1LA0RB_0RF0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_16378_12 : ~halts (TM_from_str "1RB1LF_0RC0LE_1LD0LA_0RD1RE_1LF0RB_0LG0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_16378_13 : ~halts (TM_from_str "1RB1LF_0RC0LE_1LD0LA_0RD1RE_1LF0RB_0RF0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_16378_14 : ~halts (TM_from_str "1RB1LF_0RC0LE_1LD0LA_0RD1RE_1LF0RB_1LC0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
