(* BSIM7_1527.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1527) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=17397627055 ops=264749681 p=12 *)
Lemma bsim_1527_00 : ~ halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0LF0LE_1RF0LA_1RG1RD_---0RC") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 264749697). vm_cast_no_check (eq_refl (Some false)). Qed.
