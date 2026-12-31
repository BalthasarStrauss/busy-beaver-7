(* SBC7_16905.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16905) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_16905_00 : ~halts (TM_from_str "1RB1RD_1RC1LF_1LA---_1RE0RE_0LF1RE_0LB1RG_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16905_01 : ~halts (TM_from_str "1RB1RD_1RC1LF_1RD0RG_0LE---_1RF1LE_0LA0RB_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16905_02 : ~halts (TM_from_str "1RB1RD_1RC1LF_1RD0RG_0LE---_1RF1LE_0LA0RB_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16905_03 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LA---_0RE0LF_1LF1RD_0LB0RB_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RG_0RA---_0LE0RF_1RF1LD_0RB0LB_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16905_04 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LA0LF_0RE---_1LF0RF_0LB0RF_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RG_0RA0RF_0LE---_1RF0LF_0RB0LF_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16905_05 : ~halts (TM_from_str "1RB1RD_1RC1LG_1LA1RE_1RA1LE_0RF0LD_1RC0RB_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16905_06 : ~halts (TM_from_str "1RB1RD_1RC1RA_1LA0RE_0LE1LE_0RG0LF_1LA1LC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16905_07 : ~halts (TM_from_str "1RB1RD_1RC1RA_1LA0RF_---1LE_0RF0LD_0RG0LC_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16905_08 : ~halts (TM_from_str "1RB1RD_1RC1RA_1LD0RD_0RF0LE_0LC0LE_1RA0RG_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F D [0] [0] [0] [0] [1;1;0] [0;1;0] [0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16905_09 : ~halts (TM_from_str "1RB1RD_1RC1RA_1LD0RD_0RF0LE_0LC0LE_1RA1RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F D [0] [0] [0] [0] [1;1;0] [0;1;0] [0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_16905_10 : ~halts (TM_from_str "1RB1RD_1RC1RA_1LD1RE_1RB0LE_0RA0LF_1LC1LG_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_16905_11 : ~halts (TM_from_str "1RB1RD_1RC1RA_1LD1RE_1RB0LE_0RD0LF_1LC1LG_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B D [0] [1] [0;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=110 d1=010 d1a=- *)
Lemma sbc7_16905_12 : ~halts (TM_from_str "1RB1RD_1RC1RA_1RD1LF_0RE0LG_1LB---_1LG0RD_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D A [1] [1] [1] [1] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16905_13 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LA0LD_1LG0RE_0RF---_1RG0LD_1LC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C G [1] [1] [1;0] [1] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16905_14 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LA0LD_1LG0RE_0RF---_1RG0LD_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C G [1] [1] [1;0] [1] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.
