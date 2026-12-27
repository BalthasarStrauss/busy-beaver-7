(* BSIM7_4533.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4533) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119284683330 ops=22606191 p=8 *)
Lemma bsim_4533_00 : halts (TM_from_str "1RB0RF_1LC0RE_1LF0LD_1LA1LG_1RA1RB_0LD0RB_0LF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22606207). vm_cast_no_check (eq_refl (Some true)). Qed.
