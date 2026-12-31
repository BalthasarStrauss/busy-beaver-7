(* SBC7_19972.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19972) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19972_00 : ~halts (TM_from_str "1RB1LG_1LC0RD_0LE1LA_0RB1LA_1RF---_1LD0LC_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_0RE1RA_0LB1RA_1LF---_1RD0RC_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19972_01 : ~halts (TM_from_str "1RB1LG_1LC0RD_0LF0LD_0LE0LB_1RF---_0LA1LF_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_0RF0RD_0RE0RB_1LF---_0RA1RF_1LA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19972_02 : ~halts (TM_from_str "1RB1LG_1LC0RD_0LF0LD_1RA1LE_0RE0LB_0RD---_1RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19972_03 : ~halts (TM_from_str "1RB1LG_1LC0RD_0LF0LD_1RA1LE_0RE0LB_0RD0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19972_04 : ~halts (TM_from_str "1RB1LG_1LC0RD_0LF0LD_1RA1LE_0RE0LB_0RG---_1RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19972_05 : ~halts (TM_from_str "1RB1LG_1LC0RD_0LG1LA_0LF1LE_0RB---_1RE0LC_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_0RG1RA_0RF1RE_0LB---_1LE0RC_1LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19972_06 : ~halts (TM_from_str "1RB1LG_1LC0RD_0RA0LD_1RA1LE_0RE0LF_1LC---_1RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19972_07 : ~halts (TM_from_str "1RB1LG_1LC0RD_0RB0LD_1RE0LF_1RB0RC_1LA---_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19972_08 : ~halts (TM_from_str "1RB1LG_1LC0RD_0RG0LD_1RA1LE_0RE0LF_1LC0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19972_09 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA0LB_0RE0LA_1LF0RC_0LC0LF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_1RA0RB_0LE0RA_1RF0LC_0RC0RF_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A F [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19972_10 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA0LC_1LD1LE_1RF---_0LC0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_1RA0RC_1RD1RE_1LF---_0RC0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19972_11 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA0LC_1LD1LE_1RF---_0RB0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_1RA0RC_1RD1RE_1LF---_0LB0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D G C [0] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19972_12 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA0LC_1LD1LE_1RF---_1LC0RA_0LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_1RA0RC_1RD1RE_1LF---_1RC0LA_0RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19972_13 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA0LC_1LD1LE_1RF---_1LC0RA_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_1RA0RC_1RD1RE_1LF---_1RC0LA_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D G C [0] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19972_14 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA0LC_1LD1LE_1RF---_1LC0RA_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_1RA0RC_1RD1RE_1LF---_1RC0LA_1LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.
