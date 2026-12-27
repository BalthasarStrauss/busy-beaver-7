(* BSIM7_4558.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4558) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36310481649825 ops=25401390 p=12 *)
Lemma bsim_4558_00 : halts (TM_from_str "1RB1LG_1LC1RE_---0LD_1LE0LE_1LF0RE_1LA0LC_1LD0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25401406). vm_cast_no_check (eq_refl (Some true)). Qed.
