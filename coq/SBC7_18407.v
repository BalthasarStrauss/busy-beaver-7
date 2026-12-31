(* SBC7_18407.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18407) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_18407_00 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1LC_0RB0RG_0RF0LD_1RB1RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_18407_01 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1LG_0RB0LG_1RF1RD_0RA0LE_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [1] [1] [1] [0;1;1] [1;1;1] [1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_18407_02 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1LG_0RB0LG_1RF1RD_0RA0RB_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [1] [1] [1] [0;1;1] [1;1;1] [1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18407_03 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1RF_0LB1RD_1LF0RG_0RE0RC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18407_04 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LA_1RD1RA_0RF0LC_1RB0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18407_05 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LA_1RD1RA_0RF0LC_1RB0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18407_06 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LA_1RD1RA_0RF0LC_1RB0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18407_07 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LA_1RD1RA_0RF0RG_1RB0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18407_08 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LA_1RD1RA_0RF0RG_1RB0RF_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18407_09 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LA_1RD1RA_0RF1LD_1RB0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18407_10 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LA_1RD1RA_0RF1LD_1RB0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18407_11 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LA_1RD1RA_0RF1LD_1RB0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18407_12 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LA_1RD1RA_0RF1RG_1RB0RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18407_13 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LA_1RD1RA_0RF1RG_1RB0RA_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18407_14 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LA_1RD1RA_0RF1RG_1RB0RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
