(* SBC7_18151.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18151) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18151_00 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LD0LF_1LA1RD_1RF---_0RA0RG_1RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18151_01 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LD0LG_1LA1RD_1RF1RC_0RA0RE_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18151_02 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LD0RG_1LA1RD_1RF1LB_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18151_03 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LD1RF_1LA1RD_1RF0LG_0RA0RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18151_04 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LB0LD_1LA1RD_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18151_05 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LB1LD_1LA0LF_0RF1RG_0RA1LA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18151_06 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD---_1LA1RD_1RF0RG_0RA0RE_0LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18151_07 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD---_1LA1RD_1RF1RG_0RA0RE_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18151_08 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD---_1LA1RD_1RF1RG_1LA0RE_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18151_09 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD---_1LA1RF_1RF1RG_1LA0RE_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18151_10 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD0RG_1LA0LF_0RF0LF_0RA1LA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18151_11 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1LD_1LA0LF_0RF1RG_0RA1LA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18151_12 : ~halts (TM_from_str "1RB0LD_1LB0RC_1RE1RD_1LA0LC_0RB1RF_0RB0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18151_13 : ~halts (TM_from_str "1RB0LD_1LC---_1LE0LD_0RB1LC_1RF0RC_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18151_14 : ~halts (TM_from_str "1RB0LD_1LC---_1LE0LD_0RB1LC_1RF0RD_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
