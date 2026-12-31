(* SBC7_14170.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14170) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_14170_00 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD1RA_0LE---_0RG0LF_1LA1LD_1RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B A [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14170_01 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD1RA_0LE0LG_0LF0RD_1RC0LB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14170_02 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD1RA_0LE1RC_0LF0RD_1LG0LB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14170_03 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD1RA_0LE1RC_0LF1RC_1LG0LB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14170_04 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD1RA_0LE1RC_0LF1RC_1LG0LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14170_05 : ~halts (TM_from_str "1RB0LF_0RC0RC_0LD0RE_1RE0LG_1LA1LB_0RE1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LC_0RD0LE_1LE0RG_1RA1RB_0LE1RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14170_06 : ~halts (TM_from_str "1RB0LF_0RC0RC_0LD1RF_1RE0LB_1LA0RG_0RE0LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14170_07 : ~halts (TM_from_str "1RB0LF_0RC0RC_0RD0LE_1RE0RC_1LA0LG_1LB0LC_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14170_08 : ~halts (TM_from_str "1RB0LF_0RC0RC_0RD0LE_1RE0RC_1LA1RB_1LB0LG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_14170_09 : ~halts (TM_from_str "1RB0LF_0RC0RC_0RD0LE_1RE1RC_1LA0LG_1LB1RB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_14170_10 : ~halts (TM_from_str "1RB0LF_0RC0RC_0RD0LE_1RE1RC_1LA1LG_1LB1RB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_14170_11 : ~halts (TM_from_str "1RB0LF_0RC0RC_0RD0LF_1RE---_1LA1RA_0LG0LC_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B D [0] [1] [0;1;0] [1] [1;1;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_14170_12 : ~halts (TM_from_str "1RB0LF_0RC0RC_0RD0LG_1RE1RC_1LA1RB_1LB0RE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_14170_13 : ~halts (TM_from_str "1RB0LF_0RC0RC_0RD0LG_1RE1RC_1LA1RB_1LB0RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_14170_14 : ~halts (TM_from_str "1RB0LF_0RC0RC_1LD0RF_1LE0RG_1LA0LD_1LD1RC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LC_1RD0LF_1RE0LG_1RA0RD_1RD1LC_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [1] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.
