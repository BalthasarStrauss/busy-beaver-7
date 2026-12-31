(* SBC7_13788.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13788) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_13788_00 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RF_0RE0LE_0LC1LA_0RA0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_13788_01 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RF_0RE0LE_0LC1LA_0RG0RA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_13788_02 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RF_0RE0LE_0LC1LA_1RG0RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_13788_03 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RF_1LA0LE_1LF1LA_0RA0LG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001110 d1a=- *)
Lemma sbc7_13788_04 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RG_---0LE_0LC1LF_0LE0RB_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_13788_05 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RG_0RF1RE_0LF---_0LC1LC_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_13788_06 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RG_1LA1RE_0LF---_0LC1LC_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_13788_07 : ~halts (TM_from_str "1RB0LD_1RC1RA_1RD0RG_1LE0LF_1RB1RD_1LC1LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001110 d1=001111 d1a=- *)
Lemma sbc7_13788_08 : ~halts (TM_from_str "1RB0LD_1RC1RB_0RD1LA_1LE0RA_0LF---_0RA0LG_1RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [1] [1] [0;1;0] [1] [0;0;1;1;1;0] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_13788_09 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0LA_0LE1RE_0RF1LC_1RG1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0RA_0RE1LE_0LF1RC_1LG1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13788_10 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RA_0LF1LE_1LF0RB_0RG0LB_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13788_11 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RA_1LA1LE_1LF0RB_0RA0LG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13788_12 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RA_1LA1LE_1LF0RG_0RA0LG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13788_13 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RB_1LE1LA_0RD0LF_0LG1LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LB_1RE1RA_0LD0RF_0RG1RC_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13788_14 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RD_1LF1RE_0LF---_0RB0LG_1LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
