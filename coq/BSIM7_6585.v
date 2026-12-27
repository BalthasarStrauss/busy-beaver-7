(* BSIM7_6585.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6585) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=125425046410702 ops=34037777 p=12 *)
Lemma bsim_6585_00 : ~ halts (TM_from_str "1RB0LG_0RC1LD_1LA1RD_---0LE_1RF1LC_1RF1RA_0LA0RF") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 34037793). vm_cast_no_check (eq_refl (Some false)). Qed.
