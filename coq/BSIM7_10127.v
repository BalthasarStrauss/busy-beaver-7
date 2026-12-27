(* BSIM7_10127.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10127) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=38505590680 ops=30417337 p=8 *)
Lemma bsim_10127_00 : ~ halts (TM_from_str "1RB1LF_0RC0RA_1RD0RE_1LE0LG_1RB1LD_0LA0LB_---1RF") c0.
Proof. apply (accel_nonhalts _ 8 (N.to_nat 200000) 30417353). vm_cast_no_check (eq_refl (Some false)). Qed.
