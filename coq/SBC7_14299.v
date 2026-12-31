(* SBC7_14299.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14299) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14299_00 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD0RE_1LE1LE_0RA---_1LA0LG_1LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14299_01 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1LA_0RE0LG_1LB1RF_1RD1LB_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14299_02 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1LE_1LB1RF_---0LF_0RG1LB_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14299_03 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LC1LD_1LA1LE_0RC1LG_0LD0RA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LA_1RC1RD_1RA1RE_0LC1RG_0RD0LA_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A D [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14299_04 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RG_1LA1LE_---1LD_0LG0RA_0RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LG_1RA1RE_---1RD_0RG0LA_0LC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14299_05 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD0RG_0LE0LE_1LC1LA_1LA0LE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14299_06 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1LA_0RE---_1LB1RF_0RG1LB_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14299_07 : ~halts (TM_from_str "1RB0LF_1RC1RB_0RD0RG_1RE0LC_0LA---_1LA1RF_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14299_08 : ~halts (TM_from_str "1RB0LF_1RC1RB_0RD1RG_1RE0LF_0LD---_1LA1LC_1LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14299_09 : ~halts (TM_from_str "1RB0LF_1RC1RB_0RD1RG_1RE0LF_0LD---_1LA1LC_1LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14299_10 : ~halts (TM_from_str "1RB0LF_1RC1RB_0RD1RG_1RE0LF_0LF---_1LA1LC_1LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14299_11 : ~halts (TM_from_str "1RB0LF_1RC1RB_0RD1RG_1RE0LF_0LF---_1LA1LC_1LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14299_12 : ~halts (TM_from_str "1RB0LF_1RC1RB_0RD1RG_1RE0LF_1RF---_1LA1LC_1LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14299_13 : ~halts (TM_from_str "1RB0LF_1RC1RB_0RD1RG_1RE0LF_1RF---_1LA1LC_1LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14299_14 : ~halts (TM_from_str "1RB0LF_1RC1RB_0RD1RG_1RE1RE_0LA---_1LA1LC_1LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
