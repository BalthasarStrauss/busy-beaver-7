(* BSIM7_6063.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6063) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80418739239487 ops=37427759 p=12 *)
Lemma bsim_6063_00 : halts (TM_from_str "1RB0LE_1LC1RD_1LF1LA_0RA0LE_0LG0LC_0LA1LF_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37427775). vm_cast_no_check (eq_refl (Some true)). Qed.
