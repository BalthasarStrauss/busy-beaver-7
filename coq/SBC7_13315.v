(* SBC7_13315.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13315) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_13315_00 : ~halts (TM_from_str "1RB0LB_1LC0LE_1LE0RD_---1RE_1RF1LA_1RC0RG_0LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RE_1RE0LD_---1LE_1LF1RA_1LC0LG_0RF1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G A B [0] [1] [1;1;0] [1] [0;0;0;1;1;1] [1;0;0;1;1;1] [1;1;0;1;1;0] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13315_01 : ~halts (TM_from_str "1RB0LB_1LC0LE_1LE0RD_0LC0RB_1RA0RF_1LB0RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RE_1RE0LD_0RC0LB_1LA0LF_1RB0LG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_13315_02 : ~halts (TM_from_str "1RB0LB_1LC0LE_1LF1LD_1LE0RE_0RA0RF_1RE0LG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E E B [1] [1] [1;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=110100 d1=100100 d1a=- *)
Lemma sbc7_13315_03 : ~halts (TM_from_str "1RB0LB_1LC0LE_1LF1LD_1LE0RE_0RA0RG_0LE---_1RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_13315_04 : ~halts (TM_from_str "1RB0LB_1LC0LE_1LF1LD_1LE0RE_0RA0RG_1RB---_1RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B E [1] [1] [1;1;0] [1] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_13315_05 : ~halts (TM_from_str "1RB0LB_1LC0LE_1LF1LD_1LE0RE_0RA0RG_1RE---_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E E B [1] [1] [1;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_13315_06 : ~halts (TM_from_str "1RB0LB_1LC0LE_1LF1LD_1LE0RE_0RA0RG_1RE---_1RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E E B [1] [1] [1;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_13315_07 : ~halts (TM_from_str "1RB0LB_1LC0LE_1RD1RC_1LE1RG_0RF1RE_1LG1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13315_08 : ~halts (TM_from_str "1RB0LB_1LC0LF_0LA1RD_1LB0RE_1LD0RA_0RB1LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RF_0RA1LD_1RB0LE_1RD0LA_0LB1RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13315_09 : ~halts (TM_from_str "1RB0LB_1LC0LF_0LE0RD_---1LB_1RE1RF_0RA0RG_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13315_10 : ~halts (TM_from_str "1RB0LB_1LC0LF_0RD1RD_0LA0RE_1LD1RA_0RE0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_13315_11 : ~halts (TM_from_str "1RB0LB_1LC0LF_1LA1LD_1LE0RE_0RA0RG_---0RG_1RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B E [1] [1] [1;1;0] [1] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_13315_12 : ~halts (TM_from_str "1RB0LB_1LC0LF_1LA1LD_1LE0RF_0RA0RG_---0RG_1RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B E [1] [1] [1;1;0] [1] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13315_13 : ~halts (TM_from_str "1RB0LB_1LC0LF_1LF0RD_0LG0RE_0RC1LA_0LG---_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RF_1RF0LD_0RG0LE_0LC1RA_0RG---_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C G B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13315_14 : ~halts (TM_from_str "1RB0LB_1LC0LF_1RE0LD_1LB0RC_0RA0RD_0LC0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RF_1LE0RD_1RB0LC_0LA0LD_0RC0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
